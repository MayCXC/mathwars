# MathWars

Interactive Fitch natural-deduction and algebra workbench backed by Lean 4 (`v4.37.1` + `lean-beam`) and the Gemini API, live at [https://mathwars.cloud.run](https://mathwars.cloud.run).

## System Construction

### 1. Normative `MathJSON` AST & `lean-beam` Proof Obligations
Mathematical expressions parse via a recursive-descent parser (`backend/mathwars/mathjson.py`) into normative [MathJSON](https://cortexjs.io/math-json/) S-expressions (`["LessEqual", ["Multiply", 2, "a", "b"], ["Add", ["Multiply", "a", "a"], ["Multiply", "b", "b"]]]`, with `{"num": "..."}` arbitrary-precision integers and `["Rational", p, q]` exact rationals). Unfilled proof holes project into `lean-beam`'s `Beam.LSP.Lib.ProofState` (`{"goals": [{"userName", "goalPrefix", "target", "target_math_json", "hyps": [...]}]}`).

### 2. Multi-Layer Fitch Sheet, $`\mathbf{2} \times \mathbf{2}`$ Epistemic Lattice, and Orthogonal Error Holes
Derivations are represented as a flat depth-tagged `Cell` array (`domain` | `hypothesis` | `let` | `claim` | `calc` | `goal`) in `backend/mathwars/sheet.py`:

1. **Subordinate-Bar Scope Visibility:** A prior row $`i < j`$ belongs to context $`\Gamma`$ at row $`j`$ iff its enclosing vertical Fitch bar remains open across $`[i, j]`$:
```math
\min_{k \in [i,\, j]} \mathrm{depth}[k] \ge \mathrm{depth}[i]
```
2. **Product Join-Semilattice $`(p, r) \in \{0, 1\}^2`$ & Orthogonal Hole State:** Two decoupled monotone passes compute `proved_bit` $`p \in \{0, 1\}`$ (Lean 4 kernel verification) and `refuted_bit` $`r \in \{0, 1\}`$ (exact `fractions.Fraction` / Boolean counterexample $`w_- \in S_\Gamma \setminus S_\varphi`$), forming the 4-element epistemic join-semilattice $`(p_1, r_1) \sqcup (p_2, r_2) = (p_1 \lor p_2,\; r_1 \lor r_2)`$:
   - `indeterminate` $`(0, 0)`$: neither proved nor refuted yet.
   - `proved` $`(1, 0)`$: verified by Lean 4 (`0` open holes in its subderivation).
   - `refuted` $`(0, 1)`$: exact counterexample $`w_- \models \Gamma \land \neg\varphi`$ found (pruning invalid MCTS steps in $`< 1\mathrm{ms}`$).
   - `contradiction` $`(1, 1)`$: inconsistent active hypotheses ($`\Gamma \vdash \bot`$), discharging an enclosing `¬I` / `by_contra` subordinate bar.
   - **Orthogonal Hole Syntax (`empty_hole` | `filled` | `error_hole`):** Unfilled obligations (`◯`) and localized Lean/scope syntax diagnostics (`error_hole` membranes) remain strictly separate from proposition truth/refutation.
3. **Rule Generalization from Closed Subproofs:** Closed subordinate Fitch blocks generalize their flagged variables into pattern wildcards (`Pattern(from) -> Pattern(to)`), becoming reusable rewrite and inference rules alongside Theory lemmas.

### 3. Declarative Dragging Manuscript & Per-Row Domain Probes (`frontend/`)
The browser client (`React 19`, `TypeScript`, [`dragology`](https://declarative-dragging.github.io/), `KaTeX`, `STIX Two Text` / `STIX Two Math`) renders a borderless Tufte manuscript (`#fffff8` light / `#151515` dark):
- **2D TeX Baseline SVG Box Layout & `ComponentHost` In-Place Editing:** Recursively measures `MathJSON` trees into `{ w, asc, desc, draw }` SVG layers (`<g id={nodeId} transform={translate(x, y)}>`) for nested fractions, exponents, radicals, quantifiers, and unbroken monochrome Fitch scope bars, while mounting stateful inline row editors directly inside the active bar via Dragology's `<foreignObject>` `ComponentHost`.
- **Direct Manipulation (`d.between`, `d.closest`, `d.dropTarget`, `.withFloating()`, `dragologyEmergeFrom`):** Dragging line handles reorders and indents steps across nested Fitch bars; dragging algebraic terms across relations (`=`, `≤`, `≥`) or inside sums/products interpolates along repositional `d.between` tracks; dragging hypotheses onto matching subformulas or open holes (`◯`) performs Chaudhuri subformula linking; clicking root connectives (`→`, `¬`, `∧`, `∀`) opens subordinate bars or instantiates universal hypotheses at the probed witness.
- **Per-Row Visibility Probes (`d.vary`):** Each Fitch row carries a left-gutter visibility circle projecting its satisfaction set $`\{w \in \mathcal{D} \mid \varphi(w)\}`$ onto the margin figure — adaptive 2D quadtree constraint/counterexample regions for two-variable domains, adaptive 1D curves for single-variable domains, and $`2^k`$ Boolean truth-world grids for propositional domains.

### 4. Content-Addressed Proof-DAG CvRDT & Live Streaming
Partial derivations form an immutable content-addressed join-semilattice CRDT (`CvRDT`) in Cloud Firestore (and SQLite locally):

```math
\mathrm{state\_id} = \mathrm{SHA256}(\mathrm{sequent\_id},\; \mathrm{parent\_id},\; \mathrm{canonical\_op})
```

Node sets and `children_ids` merge by set union; `(visits, value_sum)` merges by commutative addition. Updates stream live over Server-Sent Events (`/api/sequents/{sequent_id}/dag/stream`). Discharging the final indeterminate hole (`0 sorry`) automatically records the canonical Solution and unlocks **Solutions**. Clicking `◯` on an open hole runs PUCT branch search (`gemini-helium` / `gemini-4-neon` policy via Interactions API, witness pre-pruning, and zero-output-token `gemini-decision-2` value scoring via Decisions API).

### 5. Opaque RACE + RM3 + MMR `Clear` & `Clever` Ranking
Post-solve **Solutions** rank along `Balanced`, `Clear`, and `Clever` without human/bot labels or agent blocks:
- **Embeddings:** `gemini-embedding-2` (768-dim unit vectors with `task: clustering | query: ...` prefixes).
- **RACE LSH-KDE Sketches:** Streaming SimHash count-estimator arrays (`backend/mathwars/ranking.py`) with harmonic inverse-density damping:
```math
w(d) = \frac{1}{1 + d}, \qquad \sum_{i=0}^{N-1} \frac{1}{1 + i} = H_N = \Theta(\ln N)
```
- **RM3 + MMR:** Viewer-neighborhood profile interpolation paired with Maximal Marginal Relevance diversity reranking.

### 6. Agent-Native MCP Server (`/mcp`)
External agents connect over Streamable HTTP (`https://mathwars.cloud.run/mcp`) to inspect Sequents, read Proof-DAG CRDT states, speculatively probe steps (`probe_sheet`, `explore_algebra`), step or search derivations (`step_proof_dag`, `search_proof_mcts`, `check_proof`), and submit or rank Solutions (`submit_solution`, `get_solutions`, `vote_solution`, `save_memory`, `recall_memory`).

## Verification & Build

```bash
# Backend lint & test suite
.venv/bin/ruff check --select E4,E7,E9,F,I backend tests
.venv/bin/pytest -v

# Frontend TypeScript check & production bundle
cd frontend
npm ci
npm run build

# Run local server (serves API, /mcp, SSE stream, and frontend/dist)
GEMINI_API_KEY=... .venv/bin/uvicorn --factory mathwars.app:create_app --reload --port 8080
```

## Container & Google Cloud Deployment

```bash
container build -t mathwars:local .
container run --rm -p 8080:8080 -e GEMINI_API_KEY=... mathwars:local
```

Google Cloud Build (`cloudbuild.yaml`) builds and deploys the multi-stage container image to Cloud Run (`https://mathwars.cloud.run`) wired to Cloud Firestore (Native mode) and Secret Manager.
