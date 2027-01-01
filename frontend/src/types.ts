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

export type JudgmentStatus = "proved" | "refuted" | "undecided" | "undecidable";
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
  plotted?: boolean;
  domain: DomainSpec | null;
  status: JudgmentStatus;
  status_label: string;
  w_pos: Record<string, string> | null;
  w_neg: Record<string, string> | null;
  scope_error: string;
  reflection_note: string;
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
  label: string;
  color: string;
  math_json: MathJson;
  w_neg: Record<string, string> | null;
  w_pos: Record<string, string> | null;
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
  status_summary: Record<JudgmentStatus, number>;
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
  sequent_id: string;
  canonical_hash: string;
  author_label: string;
  solver_count: number;
  lean_body: string;
  sheet?: SheetData;
  commentary: string;
  clear_score: number;
  clever_score: number;
  combined_score: number;
  clear_votes: number;
  clever_votes: number;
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
  axis: string;
  ranking_engine: string;
  solutions: RankedSolution[];
}
