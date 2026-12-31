# MathWars: Agent & Engineering Guidelines

## Gemini API Rules (Google Official Builder Guides, Dec 2026)
- Consult the `gemini-docs` MCP server (`gemini_search_docs` / `gemini_get_doc`) or `https://aistudio.google.com/llms.txt` before changing Gemini API code.
- Use ONLY the current Google GenAI SDK (`google-genai >= 3.2.0` in Python). Never use legacy `google-generativeai`.
- Use the **Interactions API** (`client.interactions.create`, optional `previous_interaction_id`) as the default interface for text/reasoning/structured outputs.
- Use the **Decisions API** (`client.decisions.create` with `http_options={"api_version": "v1beta"}`, `model="gemini-decision-2"`) for calibrated zero-output-token `noul` / `choice` / `score` evaluations.
- Use `client.models.embed_content(model="gemini-embedding-2", config=types.EmbedContentConfig(output_dimensionality=768))` with prompt task prefixes (`task: clustering | query: ...`), never `task_type` on Embedding 2.
- Never call deprecated models (`gemini-4-argon`, `gemini-2.5-*`, `gemini-1.5-*`).
- Keep `GEMINI_API_KEY` strictly server-side (env var / Cloud Run Secret Manager). Never read `GOOGLE_API_KEY` (which in `~/.hermes/.env` belongs to a separate account) and never expose keys in Flutter web assets or commit secrets.
- Always pin `CLOUDSDK_ACTIVE_CONFIG_NAME=mathwars` (`apatersong1@gmail.com`, project `mathwars-2027`) on every `gcloud` invocation so global `active_config` switches to `default` never cross-contaminate accounts; for local live Gemini testing, pull `GEMINI_API_KEY` in memory via `CLOUDSDK_ACTIVE_CONFIG_NAME=mathwars gcloud secrets versions access latest --secret=GEMINI_API_KEY --project=mathwars-2027`.
- Apply exponential backoff with jitter on HTTP 429 / 503.

## Architecture Invariants
- **Single Backend AST (`MathJSON` + `lean-beam` `ProofState`):** Python owns the sole mathematical parser, emitting normative `MathJSON` (`https://cortexjs.io/math-json/`) and `lean-beam` (`Beam/LSP/Lib/Goal.lean`) `ProofState` JSON. Flutter renders `MathJSON` trees directly as native widgets (Option A) with zero client-side parser and zero external math packages.
- **Zero-trust verification:** Only the Lean 4 kernel (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only) promotes a cell to Belnap `T` (`Proved`) and accepts a Sequent Solution. Gemini never validates proofs.
- **Homoiconic Fitch-Spreadsheet + Belnap A4 4VL + Reflective Tower:** Every row in a `Sheet` is a flat `Cell` evaluated through Fitch 1952 subordinate-bar visibility, exact `Fraction` Belnap/Dunn $\mathbf{A4}$ four-valued logic (`T` Proved, `F` Refuted, `B` Overdetermined, `N` Underdetermined), Explanaria `Domain -> Transformation -> Output` projections, and Level-2 homoiconic `@ops` (`@add`, `@edit`, `@indent`, `@domain`, `@plot`, `@invert`, `@lean`, `@fitch`).
- **Content-addressed Proof-DAG CRDT:** Partial derivations form an immutable content-addressed join-semilattice CRDT (`state_id = SHA256(sequent_id, parent_id, canonical_op)`) in Cloud Firestore / SQLite, stepped identically by browser UI, online PUCT MCTS, and stateless `/mcp`.
- **Agent & human agnostic ranking:** Never expose binary "human/bot" badges or block agents. Compute opaque viewer-matched `Clear` and `Clever` ratings via RACE sketches (SimHash LSH-KDE + sublinear swarm-density damping) + RM3 profile interpolation + MMR diversity reranking.
- **First-party minimal dependencies & zero login wall:** Keep `pubspec.yaml`, `pyproject.toml`, and `Dockerfile` strictly on official first-party / institutional OSS packages; anonymous visitors solve Sequents and unlock Solutions immediately.
