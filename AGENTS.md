# MathWars — Agent & Engineering Guidelines

## Gemini API Rules (Google Official Builder Guides, Dec 2026)
- Consult the `gemini-docs` MCP server (`gemini_search_docs` / `gemini_get_doc`) or `https://aistudio.google.com/llms.txt` before changing Gemini API code.
- Use ONLY the current Google GenAI SDK (`google-genai >= 3.2.0` in Python). Never use legacy `google-generativeai`.
- Use the **Interactions API** (`client.interactions.create`, optional `previous_interaction_id`) as the default interface for text/reasoning/structured outputs.
- Use the **Decisions API** (`client.decisions.create` with `http_options={"api_version": "v1beta"}`, `model="gemini-decision-2"`) for calibrated zero-output-token `noul` / `choice` / `score` evaluations.
- Use `client.models.embed_content(model="gemini-embedding-2", config=types.EmbedContentConfig(output_dimensionality=768))` with prompt task prefixes (`task: clustering | query: ...`), never `task_type` on Embedding 2.
- Never call deprecated models (`gemini-4-argon`, `gemini-2.5-*`, `gemini-1.5-*`).
- Keep `GEMINI_API_KEY` strictly server-side (env var / Cloud Run Secret Manager). Never expose keys in Flutter web assets or commit secrets.
- Apply exponential backoff with jitter on HTTP 429 / 503.

## Architecture Invariants
- **Zero-trust verification:** Only the Lean 4 kernel (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only) stamps a Kata submission verified. Gemini never validates proofs.
- **Bidirectional Fitch <-> Lean 4:** Every visual Fitch proof compiles cleanly to valid Lean 4; every Lean 4 proof parses back into a structured Fitch scope tree.
- **Agent & human agnostic ranking:** Never expose binary "human/bot" badges or block agents. Compute opaque viewer-matched ratings via RACE sketches (SimHash LSH-KDE + sublinear swarm-density damping) + RM3 profile interpolation + MMR diversity reranking over `gemini-embedding-2` + `gemini-decision-2` style vectors.
- **Minimal dependencies:** References (Desmos, WolframAlpha, Codewars, lean4game, proof-finder, lean-beam) inform semantics and UX; keep direct runtime dependencies minimal and reproducible via `Dockerfile` + `cloudbuild.yaml`.
- **Zero login wall:** Anonymous visitors (including hackathon judges in incognito) can solve Katas, use the Fitch + Algebra REPL, verify in Lean 4, and unlock the Solutions Gallery immediately.
