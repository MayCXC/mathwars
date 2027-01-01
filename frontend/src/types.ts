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

/** Hazel Deriver (Zhong & Omar 2025, arXiv:2506.10781 §III-B) 3-state proof verification status. */
export type VerificationStatus = "verified" | "indeterminate" | "erroneous";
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
  verification: VerificationStatus;
  verification_label: string;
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
  verification_summary: Record<VerificationStatus, number>;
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
  error_reason: string;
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
  challenge_sha256: string;
  repl_expression: string;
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
