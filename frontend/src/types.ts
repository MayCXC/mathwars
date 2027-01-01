export type MathJson =
  | number
  | string
  | MathJson[]
  | {
      fn?: MathJson[];
      sym?: string;
      num?: string;
      str?: string;
      id?: string;
      latex?: string;
      sourceOffsets?: [number, number];
    };

/** Motivated 2 x 2 epistemic join-semilattice `(p, r)` from decoupled proof (`p`) and refutation (`r`) passes. */
export type LatticeStatus = "indeterminate" | "proved" | "refuted" | "contradiction";
/** Orthogonal syntax/hole state (Hazel Deriver / POPL '24 localized error holes). */
export type HoleKind = "empty_hole" | "filled" | "error_hole";
export type CellRole = "domain" | "hypothesis" | "let" | "claim" | "calc" | "goal";

export interface DomainSpec {
  var: string;
  sort: string;
  lo: number;
  hi: number;
  num_items: number;
}

export interface SheetCell {
  id: string;
  depth: number;
  role: CellRole;
  label: string;
  formula: string;
  math_json: MathJson;
  latex: string;
  rule: string;
  refs: string[];
  tactic: string;
  plotted: boolean;
  plot_color: string;
  domain: DomainSpec | null;
  hole_kind: HoleKind;
  lattice: LatticeStatus;
  lattice_label: string;
  proved_bit: boolean;
  refuted_bit: boolean;
  witness: Record<string, string> | null;
  counterexample: Record<string, string> | null;
  vacuous_hypotheses: boolean;
  scope_error: string;
  diagnostic: string;
  reflection_note: string;
  /** Transient client-only Dragology provenance id for `dragologyEmergeFrom`. */
  emergeFromId?: string;
}

export interface TheoryRule {
  id: string;
  label: string;
  wildcards: string[];
  from_math_json: MathJson;
  to_math_json: MathJson;
  formula: string;
  lean_lemma: string;
  from_subproof?: boolean;
}

export interface PlotSeriesSpec {
  cell_id: string;
  role: CellRole;
  label: string;
  color: string;
  math_json: MathJson;
  counterexample: Record<string, string> | null;
  witness: Record<string, string> | null;
}

export interface SheetData {
  theorem_name: string;
  theorem_signature: string;
  signature_math_json: MathJson;
  goal_formula: string;
  goal_math_json: MathJson;
  kind: "hypothetical" | "categorical";
  cells: SheetCell[];
  fitch_text: string;
  plot_specs: {
    primary_var: string;
    domains: DomainSpec[];
    series: PlotSeriesSpec[];
  };
  rules: TheoryRule[];
  lattice_summary: Record<LatticeStatus, number>;
  hole_summary: Record<HoleKind, number>;
  counterexample_count: number;
  last_op: unknown[];
  reflection_log: string;
}

export interface KernelDiagnostic {
  line: number;
  col: number;
  severity: string;
  message: string;
  fitch_line_id: string | null;
}

export interface BeamGoalHyp {
  names: string[];
  type: string;
  type_math_json: MathJson;
}

export interface BeamGoal {
  userName?: string | null;
  goalPrefix: string;
  target: string;
  target_math_json: MathJson;
  hyps: BeamGoalHyp[];
}

export interface VerificationData {
  verified: boolean;
  kernel_available: boolean;
  elapsed_ms: number;
  axioms: string[];
  constructive: boolean;
  diagnostics: KernelDiagnostic[];
  goal_summary: string;
  proof_state: { goals: BeamGoal[] };
  try_this?: string[];
  error_reason: string;
}

export interface WorkspaceSymbolHint {
  name: string;
  signature: string;
}

export interface RowProbeResponse {
  lean_body: string;
  sheet: SheetData;
  focus_cell: SheetCell | null;
  verification: VerificationData;
  symbols: WorkspaceSymbolHint[];
}

export interface ProofNode {
  state_id: string;
  sequent_id: string;
  parent_id: string | null;
  op: unknown[];
  visits: number;
  value_sum: number;
  q_value?: number;
  children_ids: string[];
  sheet: SheetData;
  lean_body: string;
  verification: VerificationData | null;
}

export interface SequentSummary {
  id: string;
  theory: string;
  tier: number;
  title: string;
  polarity: "prove" | "disprove";
  prompt: string;
  theorem_name: string;
  theorem_signature: string;
  signature_math_json: MathJson;
  signature_latex?: string;
  challenge_sha256: string;
  repl_expression: string;
  solve_count?: number;
  solution_count?: number;
  solved: boolean;
}

export interface SequentDetail extends SequentSummary {
  hints: string[];
  starter_lean: string;
  starter_sheet: SheetData;
  root_state_id: string;
}

export interface RankedSolution {
  id: string;
  author_label: string;
  solver_count: number;
  lean_body: string;
  sheet?: SheetData;
  commentary: string;
  matched_ratings: {
    clear: number;
    clever: number;
    mmr_score: number;
  };
  raw_votes: {
    clear: number;
    clever: number;
  };
  viewer_votes: Record<string, number>;
  metrics: {
    step_count: number;
    token_count: number;
    fitch_depth: number;
    constructive: boolean;
    axioms: string[];
  };
}

export interface SolutionsResponse {
  sequent_id: string;
  unlocked: boolean;
  axis?: string;
  ranking_engine?: string;
  solutions: RankedSolution[];
}
