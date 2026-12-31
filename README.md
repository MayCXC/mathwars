# MathWars

Homoiconic Fitch-spreadsheet, Explanaria domain grapher, and Lean 4 formal verification arena powered by the Gemini API.

## System Construction

### 1. Single Backend AST (`MathJSON` + `lean-beam` `ProofState`)
All mathematical parsing lives in a single recursive-descent engine (`backend/mathwars/mathjson.py`, `backend/mathwars/sheet.py`). Every expression projects into normative [MathJSON](https://cortexjs.io/math-json/) S-expressions (`["LessEqual", ["Multiply", 2, "a", "x"], ["Add", ["Power", "x", 2], ["Power", "a", 2]]]`, with `{"num": "..."}` arbitrary-precision integers and `["Rational", p, q]` exact rationals), while proof obligations conform to `lean-beam`'s `Beam.LSP.Lib.ProofState` (`{"goals": [{"userName", "goalPrefix", "target", "target_math_json", "hyps": [...]}]}`).

### 2. Flat `Sheet` Reducer, Belnap $\mathbf{A4}$ Four-Valued Logic, and Reflective `@ops`
Every derivation state is a flat `Cell` array (`domain` | `hypothesis` | `let` | `claim` | `calc` | `goal`) processed by four decoupled passes on every `reduce_sheet(Sheet, Op)` step:

1. **Homoiconic Bijection:** Canonical Fitch 1952 subordinate-bar text (`1 | | h1 : 2*a*b <= a*a + b*b [Have]`) $\leftrightarrow$ `Sheet` $\leftrightarrow$ indented Lean 4 tactic body with line-level source maps.
2. **Subordinate-Bar Citation Visibility:** Verifies every cited reference in row $`j`$ belongs to an un-discharged enclosing vertical bar:
```math
\min_{k \in [i,\, j]} \mathrm{depth}[k] \ge \mathrm{depth}[i]
```
3. **Exact Rational Belnap/Dunn $\mathbf{A4}$ Sweep:** Evaluates active enclosing hypotheses $`\Gamma`$ and row $`\varphi`$ in exact `fractions.Fraction` arithmetic across flagged Explanaria `Domain` intervals:
   - `T` (`Proved`): Verified by the Lean 4 kernel (`0 sorry`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only).
   - `F` (`Refuted`): Exact countermodel $`w_-`$ satisfies $`\Gamma(w_-) \land \neg\varphi(w_-)`$ with no satisfying witness $`w_+`$. Enables reflective `(@invert id)` negation.
   - `B` (`Overdetermined`): Both $`w_+`$ ($`\Gamma \land \varphi`$) and $`w_-`$ ($`\Gamma \land \neg\varphi`$) exist (independence relative to $`\Gamma`$, blocking spurious negation traps), or $`\Gamma`$ is contradictory inside a `¬I` subordinate proof.
   - `N` (`Underdetermined`): Unfalsified intermediate awaiting kernel proof.
4. **Reflective Level-2 Tower:** UI buttons, the REPL command bar, online MCTS, and `/mcp` agents dispatch the same homoiconic S-expression operations (`@add`, `@edit`, `@delete`, `@indent`, `@subproof`, `@domain`, `@plot`, `@invert`, `@lean`, `@fitch`).

### 3. Content-Addressed Proof-DAG CRDT & Online PUCT MCTS
Partial derivations form an immutable content-addressed join-semilattice CRDT in Cloud Firestore (and SQLite locally):

```math
\mathrm{state\_id} = \mathrm{SHA256}(\mathrm{sequent\_id},\; \mathrm{parent\_id},\; \mathrm{canonical\_op})
```

Node sets and `children_ids` merge by set union; `(visits, value_sum)` merges by commutative addition (`Firestore.Increment`). Online PUCT MCTS expands candidate `@ops` via the **Gemini Interactions API** (`gemini-helium` / `gemini-4-neon`), pre-prunes `F` and `B` candidates in `<1ms` via the Belnap $\mathbf{A4}$ sweep before invoking Lean / `lean-beam`, and evaluates open proof states in 0 output tokens via the **Gemini Decisions API** (`gemini-decision-2`).

### 4. Option A Native Flutter WASM Projector (`frontend/`)
Flutter Web (`--wasm`) renders normative `MathJSON` trees directly into native widgets (`MathJsonView`) with semantic sub-expression hit-testing, 60fps local `MathJSON` slider evaluation on the Explanaria `CustomPainter` canvas, and reactive `StreamBuilder` synchronization over `cloud_firestore` `.snapshots()` — with zero client-side string parser and zero external math packages (`flutter`, `cupertino_icons`, `http`, `firebase_core`, `cloud_firestore`).

### 5. Opaque RACE + RM3 + MMR `Clear` & `Clever` Ranking
Post-solve **Solutions** rank without human/bot badges or agent bans:
- **Embeddings:** `gemini-embedding-2` (768-dim unit vectors with `task: clustering | query: ...` prefixes).
- **RACE LSH-KDE Sketches:** Streaming SimHash count-estimator arrays with harmonic inverse-density damping:
```math
w(d) = \frac{1}{1 + d}, \qquad \sum_{i=0}^{N-1} \frac{1}{1 + i} = H_N = \Theta(\ln N)
```
- **RM3 + MMR:** Viewer-neighborhood interpolation paired with Maximal Marginal Relevance diversity reranking across `Clear` and `Clever` axes.

### 6. Unified 3-Pillar MCP Server (`/mcp`) & Built-In Agentic Workbench (`Agent · MCP`)
External coding agents (`npx add-mcp "<origin>/mcp"`) and the in-browser `Agent · MCP` console share one tool, prompt, resource, and persistent-memory surface:
- **Tools (`@mcp.tool`):** `list_sequents`, `get_sequent`, `step_proof_dag`, `search_proof_mcts`, `explore_algebra`, `check_proof`, `submit_solution`, `get_solutions`, `vote_solution`, `save_memory`, `recall_memory`.
- **Prompts (`@mcp.prompt`):** `fitch_guided_derivation`, `belnap_countermodel_audit`, `explanaria_algebra_probe`, `clear_vs_clever_critique`.
- **Resources (`@mcp.resource`):** `mathwars://sequents`, `mathwars://sequents/{sequent_id}/dag`, `mathwars://solvers/{solver_id}/memories`, `mathwars://spec/homoiconic-ops`.
- **Stateful Multi-Turn Tool Loop:** Chains `client.interactions.create` via `previous_interaction_id` over `FunctionCallStep` / `FunctionResultStep`, injecting durable per-solver memory notes (`solver_memories` with `MathJSON` formula ASTs) and updating the live Proof-DAG on screen whenever tool calls step or branch a derivation.

## Verification & Build

```bash
# Backend lint & test suite
.venv/bin/ruff check --select E,F,I backend tests
.venv/bin/pytest -v

# Run local server
GEMINI_API_KEY=... .venv/bin/uvicorn --factory mathwars.app:create_app --reload --port 8080

# Flutter Web (--wasm) analyzer, widget tests, and release bundle
cd frontend
flutter analyze
flutter test
flutter build web --wasm --release
```

## Container & Google Cloud Deployment

```bash
# Reproducible multi-stage OCI build (Debian + official Flutter 3.41.6 + Lean 4 v4.37.1 + Python 3.12)
container build -t mathwars:local .
container run --rm -p 8080:8080 -e GEMINI_API_KEY=... mathwars:local
```

Google Cloud Build (`cloudbuild.yaml`) builds and deploys the container image to Cloud Run wired to Cloud Firestore (Native mode) and Secret Manager.
