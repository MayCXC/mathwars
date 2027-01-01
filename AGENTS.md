# MathWars: Agent & Engineering Guidelines

## Engineering Gates (Zero Improvisation & Zero Session Salad)
- **Reference Gate:** Resolve every data shape, pass, and CLI/SDK invocation to a verified primary-source signature before writing code. Never invent flags, schemas, or minimal workarounds.
- **Diagram / Blast-Radius Gate:** Treat prompts as queries/perturbations against the commuting construction, never as local surface diffs (`patch(S_t, literal(msg_t))`). Specialize all failures to exact root causes, generalize all corrections across every affected module, and implement complete consequences of every changed assumption while keeping cross-seam arrow tests intact.

## Gemini API Rules
- Consult the `gemini-docs` MCP server (`gemini_search_docs` / `gemini_get_doc`) or `https://aistudio.google.com/llms.txt` before modifying Gemini API code.
- Use `google-genai >= 3.2.0` (`genai.Client()`, letting the SDK resolve credentials natively from environment variables). Never use legacy `google-generativeai`.
- Use the Interactions API (`client.interactions.create`, optional `previous_interaction_id`) for reasoning, structured outputs, and tool calling.
- Use the Decisions API (`client.decisions.create`, `http_options={"api_version": "v1beta"}`, `model="gemini-decision-2"`) for calibrated zero-output-token `noul` / `choice` / `score` evaluations.
- Use `client.models.embed_content(model="gemini-embedding-2", config=types.EmbedContentConfig(output_dimensionality=768))` with prompt task prefixes (`task: clustering | query: ...`), never `task_type` on Embedding 2.
- Never call deprecated models (`gemini-4-argon`, `gemini-2.5-*`, `gemini-1.5-*`).
- Keep API keys strictly server-side (env var / Cloud Run Secret Manager). Never expose keys in client web assets or commit secrets.
- Apply exponential backoff with jitter on HTTP 429 / 503.

## Architecture Invariants
- **Single AST (`MathJSON` + `lean-beam` `ProofState`):** `backend/mathwars/mathjson.py` parses formulas into normative `MathJSON` (`https://cortexjs.io/math-json/`) and projects Lean obligations into `lean-beam` (`Beam/LSP/Lib/Goal.lean`) `ProofState` JSON.
- **Zero-trust verification:** Only the Lean 4 kernel (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only) marks a derivation `verified` and records a Sequent Solution. Gemini never validates proofs.
- **Direct-manipulation Fitch manuscript (`Dragology` + Desmos row probes + Tufte layout):** `frontend/` renders a borderless serif Fitch derivation (`STIX Two Text` / `STIX Two Math` / `KaTeX`, `#fffff8` light / `#151515` dark) where multi-layer Fitch bars support row reordering/indentation (`outline.tsx`), per-row Desmos visibility circles, in-place `ComponentHost` (`<foreignObject>`) row editing with debounced warm `lean-beam` probes (`/api/proof/probe`), repositional algebraic term dragging (`graspable-math.tsx`), Chaudhuri subformula linking (`dragologyEmergeFrom`), and direct dragging of closed subordinate proofs as generalized rules, coupled to a unified domain/truth-world probe figure (`d.vary`).
- **Product `(p, r) ∈ 2 × 2` epistemic join-semilattice & orthogonal error holes:** Decoupled Ueyama passes compute `proved_bit` (`p`, Lean kernel check) and `refuted_bit` (`r`, exact rational/Boolean counterexample over active enclosing Fitch bars `min_{i..j} depth >= depth[i]`), yielding the 4-value join-semilattice (`indeterminate` `(0,0)` | `proved` `(1,0)` | `refuted` `(0,1)` | `contradiction` `(1,1)`), while keeping syntax/tactic hole state (`empty_hole` | `filled` | `error_hole`) orthogonal. Closed non-refuted subordinate proofs generalize flagged variables into wildcards as reusable rules.
- **Content-addressed Proof-DAG CvRDT:** Partial derivations form an immutable content-addressed join-semilattice CRDT (`state_id = SHA256(sequent_id, parent_id, canonical_op)`) in Cloud Firestore / SQLite, streamed live over SSE and stepped identically by direct manipulation, inline edits, stateful `lean-beam` handle-backed PUCT MCTS (`run-at-handle` / `run-with`), and `/mcp`. Discharging all open holes automatically verifies and unlocks `Solutions`.
- **Agent & human agnostic ranking:** Never expose human/bot badges or block agents. Compute viewer-matched `Clear` and `Clever` ratings via RACE sketches (SimHash LSH-KDE + harmonic swarm-density damping) + RM3 profile interpolation + MMR diversity reranking.
