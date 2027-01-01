# MathWars

Interactive Fitch natural-deduction & algebra workbench backed by Lean 4 (`v4.37.1` + `lean-beam`) and the Gemini API.

## System Construction

### 1. Normative `MathJSON` AST & `lean-beam` Proof Obligations
Mathematical expressions parse via a recursive-descent parser (`backend/mathwars/mathjson.py`) into normative [MathJSON](https://cortexjs.io/math-json/) S-expressions (`["LessEqual", ["Multiply", 2, "a", "b"], ["Add", ["Multiply", "a", "a"], ["Multiply", "b", "b"]]]`, with `{"num": "..."}` arbitrary-precision integers and `["Rational", p, q]` exact rationals). Open proof obligations project into `lean-beam`'s `Beam.LSP.Lib.ProofState` (`{"goals": [{"userName", "goalPrefix", "target", "target_math_json", "hyps": [...]}]}`).

### 2. Fitch Subordinate Proofs, Curry–Howard Typed Holes, and Self-Applicable Rules
Derivations are represented as a flat depth-tagged `Cell` array (`domain` | `hypothesis` | `let` | `claim` | `calc` | `goal`) in `backend/mathwars/sheet.py`:

1. **Subordinate-Bar Scope Visibility:** A prior row $`i < j`$ is in context $`\Gamma`$ at row $`j`$ iff its enclosing vertical Fitch bar remains open across $`[i, j]`$:
```math
\min_{k \in [i,\, j]} \mathrm{depth}[k] \ge \mathrm{depth}[i]
```
2. **Constructive Inhabitation & Exact Rational Witness Sweep:** Every open claim or goal hole is evaluated across active enclosing domains in exact `fractions.Fraction` arithmetic alongside Lean 4 verification:
   - `proved`: Inhabited by a Lean 4 verified proof term (`0 sorry`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only).
   - `refuted`: Exact countermodel $`w_-`$ satisfies $`\Gamma(w_-) \land \neg\varphi(w_-)`$ with no satisfying witness $`w_+`$, enabling constructive negation (`@negate`).
   - `undecided`: Open typed hole (`? : A`) awaiting derivation.
   - `undecidable`: Both $`w_+`$ ($`\Gamma \land \varphi`$) and $`w_-`$ ($`\Gamma \land \neg\varphi`$) exist under current assumptions $`\Gamma`$ (indicating a missing premise rather than a universally false statement).
3. **Rule Generalization from Closed Subproofs:** Closed subordinate blocks generalize their flagged variables into pattern wildcards (`Pattern(from) -> Pattern(to)`), becoming directly draggable rewrite and inference lemmas alongside Theory lemmas.

### 3. Declarative Dragging Manuscript & Linked Domain Geometry (`frontend/`)
The browser client (`React 19`, `TypeScript`, [`dragology`](https://declarative-dragging.github.io/), `KaTeX`, `STIX Two Text` / `STIX Two Math`) renders a borderless Tufte manuscript (`#fffff8` light / `#151515` dark):
- **2D TeX Baseline SVG Box Layout:** Recursively measures `MathJSON` trees into `{ w, asc, desc, draw }` SVG groups (`<g id={nodeId} transform={translate(x, y)}>`) using `CanvasRenderingContext2D.measureText` font metrics for nested fractions, exponents, radicals, quantifiers, and unbroken monochrome Fitch vertical scope bars.
- **Direct Manipulation (`d.dropTarget`, `d.closest`, `.withFloating()`):** Clicking a root goal connective (`→`, `¬`, `∧`) opens the corresponding subordinate Fitch bar or splits the goal; dragging visible hypotheses, algebraic terms, or lemmas onto matching subformulas performs Chaudhuri subformula linking, relational term transposition, and pattern rewriting.
- **Adaptive 1D & 2D Quadtree Witness Plots (`d.vary`):** Single-variable domains plot via recursive collinearity/bisection sampling; two-variable inequalities subdivide the $`(a, b)`$-plane via an adaptive quadtree shading countermodel regions, with a directly draggable witness point updating live evaluations across the derivation.

### 4. Content-Addressed Proof-DAG CvRDT & Automatic Completion
Partial derivations form an immutable content-addressed join-semilattice CRDT (`CvRDT`) in Cloud Firestore (and SQLite locally):

```math
\mathrm{state\_id} = \mathrm{SHA256}(\mathrm{sequent\_id},\; \mathrm{parent\_id},\; \mathrm{canonical\_op})
```

Node sets and `children_ids` merge by set union; `(visits, value_sum)` merges by commutative addition. Every Proof-DAG transition verifies automatically against Lean 4 — the moment a transition discharges the final open hole (`0 sorry`), the canonical Solution is scored, embedded, recorded, and **Solutions** unlocks in place. Clicking `?` on an open hole runs PUCT branch search (`gemini-helium` / `gemini-4-neon` policy via Interactions API, `<1ms` witness pre-pruning, and zero-output-token `gemini-decision-2` value scoring via Decisions API).

### 5. Opaque RACE + RM3 + MMR `Clear` & `Clever` Ranking
Post-solve **Solutions** rank along `Balanced`, `Clear`, and `Clever` without human/bot labels or agent blocks:
- **Embeddings:** `gemini-embedding-2` (768-dim unit vectors with `task: clustering | query: ...` prefixes).
- **RACE LSH-KDE Sketches:** Streaming SimHash count-estimator arrays (`backend/mathwars/ranking.py`) with harmonic inverse-density damping:
```math
w(d) = \frac{1}{1 + d}, \qquad \sum_{i=0}^{N-1} \frac{1}{1 + i} = H_N = \Theta(\ln N)
```
- **RM3 + MMR:** Viewer-neighborhood profile interpolation paired with Maximal Marginal Relevance diversity reranking.

### 6. Stateless MCP Server (`/mcp`)
External agents connect over stateless Streamable HTTP (`<origin>/mcp`) to inspect Sequents, read Proof-DAG CRDT states, probe symbolic identities (`explore_algebra`), step or search derivations (`step_proof_dag`, `search_proof_mcts`, `check_proof`), and submit or rank Solutions (`submit_solution`, `get_solutions`, `vote_solution`, `save_memory`, `recall_memory`).

## Verification & Build

```bash
# Backend lint & test suite
.venv/bin/ruff check --select E4,E7,E9,F,I backend tests
.venv/bin/pytest -v

# Frontend TypeScript check & production bundle
cd frontend
npm run build

# Run local server (serves API, /mcp, and frontend/dist)
GEMINI_API_KEY=... .venv/bin/uvicorn --factory mathwars.app:create_app --reload --port 8080
```

## Container & Google Cloud Deployment

```bash
container build -t mathwars:local .
container run --rm -p 8080:8080 -e GEMINI_API_KEY=... mathwars:local
```

Google Cloud Build (`cloudbuild.yaml`) builds and deploys the multi-stage container image to Cloud Run wired to Cloud Firestore (Native mode) and Secret Manager.
