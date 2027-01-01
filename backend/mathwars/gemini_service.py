"""Runtime Gemini API service using official `google-genai >= 3.2.0`.

Strictly follows the Dec 2026 Google AI Studio Builder Guides:
- Interactions API (`client.interactions.create` + `previous_interaction_id` + Pydantic
  `response_format`) for interactive Fitch-step compilation, MCTS policy expansion, Lean proof
  annotation, and Sequent Studio.
- Decisions API (`client.decisions.create` on `gemini-decision-2`, `v1beta`, 0 output tokens)
  for fast (~143ms) Clear/Clever rubric scoring and MCTS open-state value estimation.
- Embeddings API (`client.models.embed_content` on `gemini-embedding-2`, `output_dimensionality=768`,
  prompt task prefixes, never `task_type`) for RACE + RM3 + MMR style vectors.
- Exponential backoff with random jitter on HTTP 429 / 503.
"""

from __future__ import annotations

import hashlib
import logging
import random
import time
from collections.abc import Callable
from typing import Any, TypeVar

import numpy as np
from pydantic import BaseModel, Field

from .config import Settings

logger = logging.getLogger(__name__)
T = TypeVar("T")


class CompiledStepResponse(BaseModel):
    lean_tactic: str = Field(description="Valid Lean 4 tactic(s) implementing this Fitch step.")
    fitch_formula: str = Field(default="", description="Mathematical proposition established by this step.")
    fitch_rule: str = Field(
        description="Concise Fitch 1952 justification label (e.g. 'Have', 'Reit', 'Calc', 'Omega', '→E')."
    )
    explanation: str = Field(description="One crisp mathematical sentence explaining the step.")


class MctsCandidateOp(BaseModel):
    op_sexpr: str = Field(
        description='Homoiconic Level-2 operation S-expression, e.g. (@add claim "0 <= (a - b) * (a - b)" Have "exact MathWars.int_sq_nonneg (a - b)") or (@invert c2).'
    )
    prior: float = Field(ge=0.01, le=1.0, description="Policy prior probability in [0.01, 1.0].")


class MctsPolicyResponse(BaseModel):
    candidates: list[MctsCandidateOp] = Field(default_factory=list)


class AnnotatedLine(BaseModel):
    line_index: int = Field(description="1-based line number in the Lean tactic body.")
    math_summary: str = Field(description="Plain-math description of what this line establishes.")
    fitch_rule: str = Field(description="Human-readable Fitch rule label.")


class ProofAnnotationResponse(BaseModel):
    strategy_summary: str = Field(description="High-level 1-2 sentence mathematical summary of the proof.")
    lines: list[AnnotatedLine] = Field(default_factory=list)


class GeneratedSequentResponse(BaseModel):
    title: str = Field(description="Concise, evocative Sequent title.")
    theory: str = Field(description="One of: Fitch Logic, Applied Algebra, Number Theory, Prove or Disprove.")
    tier: int = Field(ge=1, le=5, description="Complexity tier (1=entry, 5=deep).")
    polarity: str = Field(description="'prove' or 'disprove'.")
    prompt: str = Field(description="Clear mathematical statement and domain intuition for the solver.")
    theorem_name: str = Field(description="Valid Lean 4 snake_case identifier.")
    theorem_signature: str = Field(
        description="Lean 4 theorem signature after the name and before `:= by`, using only Lean Core + MathWarsLib."
    )
    reference_solution: str = Field(
        description="Complete valid Lean 4 tactic body (no `sorry`) that proves the theorem."
    )
    repl_expression: str = Field(
        default="",
        description="Optional algebraic expression or relation for the domain plot.",
    )


def _with_backoff(fn: Callable[[], T], *, max_attempts: int = 3) -> T:
    """Retry transient 429 / 503 Gemini API errors with exponential backoff and random jitter."""
    last_exc: Exception | None = None
    for attempt in range(max_attempts):
        try:
            return fn()
        except Exception as exc:
            msg = str(exc).lower()
            is_hard_cap = "spending cap" in msg or "api_key_invalid" in msg or "permission_denied" in msg
            is_transient = (not is_hard_cap) and any(
                tok in msg for tok in ("429", "503", "resource_exhausted", "unavailable", "overloaded")
            )
            if not is_transient or attempt == max_attempts - 1:
                raise
            last_exc = exc
            delay = (0.6 * (2**attempt)) + random.uniform(0.05, 0.35)
            logger.warning(
                "Transient Gemini API error (attempt %d/%d), retrying in %.2fs: %s",
                attempt + 1,
                max_attempts,
                delay,
                exc,
            )
            time.sleep(delay)
    raise last_exc  # pragma: no cover


def deterministic_offline_embedding(text: str, dim: int = 768) -> np.ndarray:
    """Deterministic unit-norm fallback vector ONLY when `GEMINI_API_KEY` is unset (local offline tests)."""
    vec = np.zeros(dim, dtype=np.float64)
    tokens = (text or "").lower().split()
    if not tokens:
        vec[0] = 1.0
        return vec
    for tok in tokens:
        digest = hashlib.sha256(tok.encode("utf-8")).digest()
        idx = int.from_bytes(digest[:4], "little") % dim
        sign = 1.0 if (digest[4] & 1) == 0 else -1.0
        vec[idx] += sign
        idx2 = int.from_bytes(digest[8:12], "little") % dim
        vec[idx2] += 0.5 * sign
    norm = float(np.linalg.norm(vec))
    return vec / norm if norm > 1e-12 else vec


class GeminiService:
    """Runtime wrapper over official `google-genai` Interactions, Decisions, and Embeddings APIs."""

    def __init__(self, settings: Settings, *, enabled: bool = True) -> None:
        self.settings = settings
        self._enabled = enabled
        self._client: Any = None
        self._v1beta_client: Any = None

    @property
    def configured(self) -> bool:
        if not self._enabled:
            return False
        try:
            self._get_client()
            return True
        except ValueError:
            return False

    def _get_client(self) -> Any:
        if self._client is None:
            from google import genai

            self._client = genai.Client()
        return self._client

    def _get_v1beta_client(self) -> Any:
        if self._v1beta_client is None:
            from google import genai

            self._v1beta_client = genai.Client(
                http_options={"api_version": "v1beta"},
            )
        return self._v1beta_client

    def compile_fitch_step(
        self,
        *,
        theorem_signature: str,
        current_lean_body: str,
        step_request: str,
        kernel_error: str = "",
        previous_interaction_id: str | None = None,
        deep: bool = False,
    ) -> dict[str, Any]:
        """Compile a Fitch / algebra step intent into Lean 4 using the Interactions API."""
        if not self.configured:
            raise RuntimeError("GEMINI_API_KEY is not configured on the server.")
        model = self.settings.model_deep if deep else self.settings.model_interactive
        prompt = (
            "You are a formal mathematics compiler translating an interactive Fitch derivation step "
            "into valid Lean 4 (v4.37, Core + MathWarsLib, NO Mathlib, NO sorry, NO native_decide).\n\n"
            f"Sequent signature:\n`{theorem_signature}`\n\n"
            f"Current tactic body:\n```lean\n{current_lean_body}\n```\n\n"
            f"Solver's Fitch/algebra step intent:\n{step_request}\n"
        )
        if kernel_error:
            prompt += f"\nLatest Lean 4 kernel diagnostic to resolve:\n```\n{kernel_error}\n```\n"
        prompt += "\nReturn clean, minimal Lean 4 tactic(s) advancing or closing this sequent."

        client = self._get_client()
        kwargs: dict[str, Any] = {
            "model": model,
            "input": prompt,
            "response_format": {
                "type": "text",
                "mime_type": "application/json",
                "schema": CompiledStepResponse.model_json_schema(),
            },
        }
        if previous_interaction_id:
            kwargs["previous_interaction_id"] = previous_interaction_id

        interaction = _with_backoff(lambda: client.interactions.create(**kwargs))
        parsed = CompiledStepResponse.model_validate_json(interaction.output_text)
        return {
            "interaction_id": getattr(interaction, "id", None),
            "model": model,
            **parsed.model_dump(),
        }

    def run_agent_turn_with_tools(
        self,
        *,
        user_message: str,
        system_context: str,
        tools: list[dict[str, Any]],
        tool_executor: Callable[[str, dict[str, Any]], dict[str, Any]],
        previous_interaction_id: str | None = None,
        deep: bool = False,
        max_tool_rounds: int = 4,
    ) -> dict[str, Any]:
        """Multi-step Interactions API agent loop with MCP tool calling & `previous_interaction_id` memory."""
        if not self.configured:
            raise RuntimeError("GEMINI_API_KEY is not configured on the server.")
        import json

        model = self.settings.model_deep if deep else self.settings.model_interactive
        client = self._get_client()
        kwargs: dict[str, Any] = {
            "model": model,
            "system_instruction": system_context,
            "input": user_message,
            "tools": tools,
        }
        if previous_interaction_id:
            kwargs["previous_interaction_id"] = previous_interaction_id

        interaction = _with_backoff(lambda: client.interactions.create(**kwargs))
        tool_traces: list[dict[str, Any]] = []

        for _ in range(max_tool_rounds):
            steps = getattr(interaction, "steps", None) or []
            fc_steps = [s for s in steps if getattr(s, "type", "") == "function_call"]
            if not fc_steps:
                break
            result_inputs: list[dict[str, Any]] = []
            for fc in fc_steps:
                fname = str(getattr(fc, "name", ""))
                fargs = dict(getattr(fc, "arguments", {}) or {})
                call_id = str(getattr(fc, "id", ""))
                try:
                    out = tool_executor(fname, fargs)
                    is_err = False
                except Exception as exc:
                    out = {"error": str(exc)}
                    is_err = True
                tool_traces.append(
                    {
                        "tool": fname,
                        "arguments": fargs,
                        "result": out,
                        "is_error": is_err,
                    }
                )
                result_inputs.append(
                    {
                        "type": "function_result",
                        "call_id": call_id,
                        "name": fname,
                        "is_error": is_err,
                        "result": [{"type": "text", "text": json.dumps(out)}],
                    }
                )
            next_prev_id = getattr(interaction, "id", None)
            interaction = _with_backoff(
                lambda ri=result_inputs, pid=next_prev_id: client.interactions.create(
                    model=model,
                    system_instruction=system_context,
                    input=ri,
                    tools=tools,
                    previous_interaction_id=pid,
                )
            )

        return {
            "interaction_id": getattr(interaction, "id", None),
            "model": model,
            "reply": (getattr(interaction, "output_text", "") or "").strip(),
            "tool_traces": tool_traces,
        }

    def propose_mcts_ops(
        self,
        *,
        theorem_signature: str,
        current_lean_body: str,
        homoiconic_fitch: str,
        k: int = 3,
    ) -> list[dict[str, Any]]:
        """Propose `k` candidate Level-2 `@ops` for online PUCT MCTS expansion via Interactions API."""
        if not self.configured:
            raise RuntimeError("GEMINI_API_KEY is not configured on the server.")
        client = self._get_client()
        prompt = (
            f"Propose up to {k} distinct next Fitch derivation steps as Level-2 homoiconic S-expressions "
            "for Lean 4 v4.37 (Core + MathWarsLib, NO Mathlib, NO sorry). Use ONLY:\n"
            '- `(@intro "goal")` when the open goal is an implication `A → B` or negation `¬A` (opens a nested Fitch subordinate bar),\n'
            '- `(@add {"depth": <d>, "role": "claim", "label": "<h>", "formula": "<distinct_intermediate_prop>", "rule": "Have", "tactic": "<lean_tactic>"})` for a distinct intermediate step at the active bar depth `<d>` (NEVER repeat the open goal formula as a claim), or\n'
            '- `(@edit "goal" {"rule": "<Rule>", "tactic": "<lean_tactic>"})` to discharge the existing open goal hole in-place (NEVER emit `@add goal` and NEVER use `exact fun ... =>` lambda shortcuts instead of `@intro`).\n\n'
            f"Sequent: `{theorem_signature}`\n"
            f"Current Fitch sheet:\n```\n{homoiconic_fitch}\n```\n"
            f"Current Lean body:\n```lean\n{current_lean_body}\n```"
        )
        interaction = _with_backoff(
            lambda: client.interactions.create(
                model=self.settings.model_interactive,
                input=prompt,
                response_format={
                    "type": "text",
                    "mime_type": "application/json",
                    "schema": MctsPolicyResponse.model_json_schema(),
                },
            )
        )
        parsed = MctsPolicyResponse.model_validate_json(interaction.output_text)
        return [{"op": c.op_sexpr, "prior": c.prior} for c in parsed.candidates[:k]]

    def score_open_state_value(
        self,
        *,
        theorem_signature: str,
        lean_body: str,
        goal_summary: str,
    ) -> float:
        """Zero-output-token (~143ms) MCTS open-state value head via Gemini Decisions API (`gemini-decision-2`)."""
        if not self.configured:
            return 0.5
        client = self._get_v1beta_client()
        payload = (
            f"Sequent: {theorem_signature}\n"
            f"Partial Lean 4 derivation:\n{lean_body}\n"
            f"Remaining open goals:\n{goal_summary}\n"
        )
        result = _with_backoff(
            lambda: client.decisions.create(
                model=self.settings.model_decision,
                input=payload,
                questions={
                    "proof_progress": {
                        "type": "score",
                        "instructions": "How close is this partial derivation to cleanly closing the Lean 4 sequent?",
                        "criteria": [
                            "Stuck, circular, or moving away from the target sequent.",
                            "Valid setup step (e.g. intro or case split) with substantial work remaining.",
                            "Establishes key intermediate lemmas directly reducing the remaining goal.",
                            "One routine tactic step away from completing the proof.",
                        ],
                    },
                },
            )
        )
        return round(float(result.answers["proof_progress"].score) / 3.0, 4)

    def annotate_proof(
        self,
        *,
        theorem_signature: str,
        lean_body: str,
    ) -> dict[str, Any]:
        """Translate a verified Lean 4 proof into readable Fitch mathematical annotations."""
        if not self.configured:
            raise RuntimeError("GEMINI_API_KEY is not configured on the server.")
        client = self._get_client()
        prompt = (
            "Explain this kernel-verified Lean 4 derivation line by line as clear Fitch 1952 natural deduction.\n\n"
            f"Sequent: `{theorem_signature}`\n```lean\n{lean_body}\n```"
        )
        interaction = _with_backoff(
            lambda: client.interactions.create(
                model=self.settings.model_interactive,
                input=prompt,
                response_format={
                    "type": "text",
                    "mime_type": "application/json",
                    "schema": ProofAnnotationResponse.model_json_schema(),
                },
            )
        )
        parsed = ProofAnnotationResponse.model_validate_json(interaction.output_text)
        return {
            "interaction_id": getattr(interaction, "id", None),
            "model": self.settings.model_interactive,
            **parsed.model_dump(),
        }

    def generate_sequent(self, *, topic_prompt: str) -> dict[str, Any]:
        """Sequent Studio: synthesize a brand-new Lean 4 sequent + reference proof via Interactions API."""
        if not self.configured:
            raise RuntimeError("GEMINI_API_KEY is not configured on the server.")
        client = self._get_client()
        prompt = (
            "Design a crisp, self-contained MathWars Sequent in Lean 4 (v4.37) using ONLY Lean 4 Core "
            "and `MathWarsLib` (available defs: `MathWars.sumTo`, `MathWars.sumOdds`, `MathWars.eulerPoly`, "
            "`MathWars.int_sq_sub_sq`, `MathWars.int_add_sq`, `MathWars.int_sub_sq`, `MathWars.int_sq_nonneg`, "
            "`MathWars.int_am_gm`, `MathWars.nat_even_sq`, `MathWars.nat_mul_succ_even`; tactics: "
            "`intro`, `have`, `calc`, `omega`, `decide`, `simp`, `rw`, `induction`, `rcases`, `by_cases`, `exact`).\n"
            "NO Mathlib imports, NO sorry, NO native_decide.\n"
            f"Topic request:\n{topic_prompt}\n"
        )
        used_model = self.settings.model_deep
        try:
            interaction = _with_backoff(
                lambda: client.interactions.create(
                    model=used_model,
                    input=prompt,
                    response_format={
                        "type": "text",
                        "mime_type": "application/json",
                        "schema": GeneratedSequentResponse.model_json_schema(),
                    },
                )
            )
        except Exception:
            used_model = self.settings.model_interactive
            interaction = _with_backoff(
                lambda: client.interactions.create(
                    model=used_model,
                    input=prompt,
                    response_format={
                        "type": "text",
                        "mime_type": "application/json",
                        "schema": GeneratedSequentResponse.model_json_schema(),
                    },
                )
            )
        parsed = GeneratedSequentResponse.model_validate_json(interaction.output_text)
        return {
            "interaction_id": getattr(interaction, "id", None),
            "model": used_model,
            **parsed.model_dump(),
        }

    def score_proof_rubric(
        self,
        *,
        theorem_signature: str,
        lean_body: str,
        commentary: str = "",
    ) -> dict[str, Any]:
        """Single forward-pass zero-output-token Clear/Clever rubric scoring via Gemini Decisions API."""
        if not self.configured:
            return {
                "source": "offline-fallback",
                "clarity": 0.5,
                "conciseness": 0.5,
                "uses_blackbox_sledgehammer": 0.5,
                "strategy_family": "mixed",
            }
        client = self._get_v1beta_client()
        payload = f"Sequent: {theorem_signature}\nLean 4 proof:\n{lean_body}\n" + (
            f"Author notes:\n{commentary}\n" if commentary else ""
        )
        try:
            result = _with_backoff(
                lambda: client.decisions.create(
                    model=self.settings.model_decision,
                    input=payload,
                    questions={
                        "clarity": {
                            "type": "score",
                            "instructions": "How clear and legible is this derivation for a mathematician?",
                            "criteria": [
                                "Opaque golfed one-liner or noisy tactic dump hard to follow.",
                                "Somewhat readable but skips key algebraic or logical steps.",
                                "Clear structured Fitch/calc derivation with well-named intermediate steps.",
                                "Exceptionally clear derivation revealing the exact structural insight.",
                            ],
                        },
                        "conciseness": {
                            "type": "score",
                            "instructions": "How concise and non-redundant is this proof?",
                            "criteria": [
                                "Verbose or repetitive with unnecessary detours.",
                                "Moderately concise with minor extra steps.",
                                "Tight and economical with every step doing real work.",
                            ],
                        },
                        "uses_blackbox_sledgehammer": {
                            "type": "noul",
                            "instructions": "Does the proof primarily rely on a single opaque automation tactic instead of explicit steps?",
                            "criteria": {
                                "true_description": "Mostly solved by one automation call like omega/simp/decide with no intermediate steps.",
                                "false_description": "Explicitly lays out logical or algebraic reasoning steps.",
                            },
                        },
                        "strategy_family": {
                            "type": "choice",
                            "instructions": "Which proof style best describes this solution?",
                            "criteria": {
                                "algebraic_calc": "Explicit equational/inequality calculation chain or algebraic rewrite.",
                                "automation_golf": "Minimal short tactic automation or term-golfing.",
                                "constructive_fitch": "Explicit natural-deduction subordinate proofs, case splits, or induction steps.",
                                "countermodel": "Concrete witness refuting a false universal claim.",
                            },
                        },
                    },
                )
            )
        except Exception as exc:
            logger.warning("Decisions API rubric fallback activated: %s", exc)
            return {
                "source": "offline-fallback",
                "clarity": 0.5,
                "conciseness": 0.5,
                "uses_blackbox_sledgehammer": 0.5,
                "strategy_family": "mixed",
            }
        answers = result.answers
        clarity = float(answers["clarity"].score) / 3.0
        concise = float(answers["conciseness"].score) / 2.0
        sledge = float(answers["uses_blackbox_sledgehammer"].noul)
        family = str(answers["strategy_family"].choice)
        return {
            "source": self.settings.model_decision,
            "clarity": round(clarity, 4),
            "conciseness": round(concise, 4),
            "uses_blackbox_sledgehammer": round(sledge, 4),
            "strategy_family": family,
        }

    def embed_proof_style(
        self,
        *,
        lean_body: str,
        fitch_summary: str = "",
        commentary: str = "",
        rubric: dict[str, Any] | None = None,
        channel: str = "web",
    ) -> tuple[np.ndarray, str]:
        """Embed a solution + style profile into a 768-dim unit vector via `gemini-embedding-2`."""
        rubric_str = ""
        if rubric:
            rubric_str = (
                f"clear={rubric.get('clarity', 0.5):.2f} "
                f"concise={rubric.get('conciseness', 0.5):.2f} "
                f"sledge={rubric.get('uses_blackbox_sledgehammer', 0.5):.2f} "
                f"family={rubric.get('strategy_family', 'mixed')} "
            )
        content = (
            f"channel={channel} {rubric_str}\n"
            f"fitch={fitch_summary[:600]}\n"
            f"lean={lean_body[:1600]}\n"
            f"notes={commentary[:400]}"
        ).strip()

        if not self.configured:
            return deterministic_offline_embedding(content, dim=self.settings.embedding_dim), "offline-fallback"

        from google.genai import types

        client = self._get_client()
        formatted = f"task: clustering | query: {content}"
        try:
            res = _with_backoff(
                lambda: client.models.embed_content(
                    model=self.settings.model_embedding,
                    contents=formatted,
                    config=types.EmbedContentConfig(output_dimensionality=self.settings.embedding_dim),
                )
            )
            vals = np.asarray(res.embeddings[0].values, dtype=np.float64)
            norm = float(np.linalg.norm(vals))
            if norm > 1e-12:
                vals = vals / norm
            return vals, self.settings.model_embedding
        except Exception as exc:
            logger.warning("Embedding API fallback activated: %s", exc)
            return deterministic_offline_embedding(content, dim=self.settings.embedding_dim), "offline-fallback"
