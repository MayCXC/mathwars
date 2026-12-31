/// Core data models for MathWars Flutter Web (`--wasm`) projector.
///
/// Consumes normative `MathJSON` (`https://cortexjs.io/math-json/`), `lean-beam`
/// `ProofState` (`Beam/LSP/Lib/Goal.lean`), Belnap/Dunn A4 4VL states (`T`/`F`/`B`/`N`),
/// and content-addressed Proof-DAG CRDT nodes directly from the backend.
library;

class DomainSpecModel {
  DomainSpecModel({
    required this.varName,
    required this.sort,
    required this.lo,
    required this.hi,
    required this.numItems,
  });

  final String varName;
  final String sort;
  final int lo;
  final int hi;
  final int numItems;

  Map<String, dynamic> toJson() => {
        'var': varName,
        'sort': sort,
        'lo': lo,
        'hi': hi,
        'num_items': numItems,
      };

  factory DomainSpecModel.fromJson(Map<String, dynamic> json) => DomainSpecModel(
        varName: (json['var'] ?? 'x').toString(),
        sort: (json['sort'] ?? 'Integers').toString(),
        lo: (json['lo'] as num?)?.toInt() ?? -4,
        hi: (json['hi'] as num?)?.toInt() ?? 4,
        numItems: (json['num_items'] as num?)?.toInt() ?? 9,
      );
}

class SheetCellModel {
  SheetCellModel({
    required this.id,
    required this.depth,
    required this.role,
    required this.label,
    required this.formula,
    required this.mathJson,
    required this.latex,
    required this.rule,
    required this.refs,
    required this.tactic,
    required this.plotted,
    required this.val4,
    required this.val4Label,
    this.domain,
    this.wPos,
    this.wNeg,
    this.scopeError = '',
    this.reflectionNote = '',
  });

  final String id;
  final int depth;
  final String role; // domain | hypothesis | let | claim | calc | goal
  final String label;
  final String formula;
  final dynamic mathJson;
  final String latex;
  final String rule;
  final List<String> refs;
  final String tactic;
  final bool plotted;
  final DomainSpecModel? domain;
  final String val4; // T | F | B | N
  final String val4Label;
  final Map<String, String>? wPos;
  final Map<String, String>? wNeg;
  final String scopeError;
  final String reflectionNote;

  Map<String, dynamic> toJson() => {
        'id': id,
        'depth': depth,
        'role': role,
        'label': label,
        'formula': formula,
        'math_json': mathJson,
        'latex': latex,
        'rule': rule,
        'refs': refs,
        'tactic': tactic,
        'plotted': plotted,
        if (domain != null) 'domain': domain!.toJson(),
        'val4': val4,
        if (wPos != null) 'w_pos': wPos,
        if (wNeg != null) 'w_neg': wNeg,
        'scope_error': scopeError,
        'reflection_note': reflectionNote,
      };

  static Map<String, String>? _parseWitness(dynamic raw) {
    if (raw is Map) {
      return raw.map((k, v) => MapEntry(k.toString(), v.toString()));
    }
    return null;
  }

  factory SheetCellModel.fromJson(Map<String, dynamic> json) => SheetCellModel(
        id: (json['id'] ?? 'c0').toString(),
        depth: (json['depth'] as num?)?.toInt() ?? 0,
        role: (json['role'] ?? 'claim').toString(),
        label: (json['label'] ?? '').toString(),
        formula: (json['formula'] ?? '').toString(),
        mathJson: json['math_json'] ?? 'Nothing',
        latex: (json['latex'] ?? '').toString(),
        rule: (json['rule'] ?? 'Have').toString(),
        refs: ((json['refs'] as List?) ?? const []).map((e) => e.toString()).toList(),
        tactic: (json['tactic'] ?? '').toString(),
        plotted: json['plotted'] == true,
        domain: json['domain'] is Map
            ? DomainSpecModel.fromJson(Map<String, dynamic>.from(json['domain'] as Map))
            : null,
        val4: (json['val4'] ?? 'N').toString(),
        val4Label: (json['val4_label'] ?? 'Underdetermined').toString(),
        wPos: _parseWitness(json['w_pos']),
        wNeg: _parseWitness(json['w_neg']),
        scopeError: (json['scope_error'] ?? '').toString(),
        reflectionNote: (json['reflection_note'] ?? '').toString(),
      );
}

class SheetPlotSeriesSpec {
  SheetPlotSeriesSpec({
    required this.cellId,
    required this.label,
    required this.colorHex,
    required this.mathJson,
    this.wNeg,
    this.wPos,
  });

  final String cellId;
  final String label;
  final String colorHex;
  final dynamic mathJson;
  final Map<String, String>? wNeg;
  final Map<String, String>? wPos;

  factory SheetPlotSeriesSpec.fromJson(Map<String, dynamic> json) => SheetPlotSeriesSpec(
        cellId: (json['cell_id'] ?? '').toString(),
        label: (json['label'] ?? '').toString(),
        colorHex: (json['color'] ?? '#38bdf8').toString(),
        mathJson: json['math_json'],
        wNeg: SheetCellModel._parseWitness(json['w_neg']),
        wPos: SheetCellModel._parseWitness(json['w_pos']),
      );
}

class SheetModel {
  SheetModel({
    required this.theoremName,
    required this.theoremSignature,
    required this.signatureMathJson,
    required this.goalFormula,
    required this.goalMathJson,
    required this.kind,
    required this.cells,
    required this.homoiconicFitch,
    required this.primaryPlotVar,
    required this.plotDomains,
    required this.plotSeries,
    required this.val4Summary,
    this.reflectionLog = '',
  });

  final String theoremName;
  final String theoremSignature;
  final dynamic signatureMathJson;
  final String goalFormula;
  final dynamic goalMathJson;
  final String kind;
  final List<SheetCellModel> cells;
  final String homoiconicFitch;
  final String primaryPlotVar;
  final List<DomainSpecModel> plotDomains;
  final List<SheetPlotSeriesSpec> plotSeries;
  final Map<String, int> val4Summary;
  final String reflectionLog;

  Map<String, dynamic> toJson() => {
        'theorem_name': theoremName,
        'theorem_signature': theoremSignature,
        'goal_formula': goalFormula,
        'cells': cells.map((c) => c.toJson()).toList(),
        'reflection_log': reflectionLog,
      };

  factory SheetModel.empty() => SheetModel(
        theoremName: '',
        theoremSignature: '',
        signatureMathJson: 'Nothing',
        goalFormula: '',
        goalMathJson: 'Nothing',
        kind: 'categorical',
        cells: const [],
        homoiconicFitch: '',
        primaryPlotVar: 'x',
        plotDomains: const [],
        plotSeries: const [],
        val4Summary: const {'T': 0, 'F': 0, 'B': 0, 'N': 0},
      );

  factory SheetModel.fromJson(Map<String, dynamic> json) {
    final ps = Map<String, dynamic>.from((json['plot_specs'] as Map?) ?? const {});
    final rawVal4 = Map<String, dynamic>.from((json['val4_summary'] as Map?) ?? const {});
    return SheetModel(
      theoremName: (json['theorem_name'] ?? '').toString(),
      theoremSignature: (json['theorem_signature'] ?? '').toString(),
      signatureMathJson: json['signature_math_json'] ?? 'Nothing',
      goalFormula: (json['goal_formula'] ?? '').toString(),
      goalMathJson: json['goal_math_json'] ?? 'Nothing',
      kind: (json['kind'] ?? 'categorical').toString(),
      cells: ((json['cells'] as List?) ?? const [])
          .map((e) => SheetCellModel.fromJson(Map<String, dynamic>.from(e as Map)))
          .toList(),
      homoiconicFitch: (json['homoiconic_fitch'] ?? '').toString(),
      primaryPlotVar: (ps['primary_var'] ?? 'x').toString(),
      plotDomains: ((ps['domains'] as List?) ?? const [])
          .map((e) => DomainSpecModel.fromJson(Map<String, dynamic>.from(e as Map)))
          .toList(),
      plotSeries: ((ps['series'] as List?) ?? const [])
          .map((e) => SheetPlotSeriesSpec.fromJson(Map<String, dynamic>.from(e as Map)))
          .toList(),
      val4Summary: rawVal4.map((k, v) => MapEntry(k, (v as num?)?.toInt() ?? 0)),
      reflectionLog: (json['reflection_log'] ?? '').toString(),
    );
  }
}

class BeamGoalHypModel {
  BeamGoalHypModel({
    required this.names,
    required this.type,
    required this.typeMathJson,
    this.value,
  });

  final List<String> names;
  final String type;
  final dynamic typeMathJson;
  final String? value;

  factory BeamGoalHypModel.fromJson(Map<String, dynamic> json) => BeamGoalHypModel(
        names: ((json['names'] as List?) ?? const []).map((e) => e.toString()).toList(),
        type: (json['type'] ?? '').toString(),
        typeMathJson: json['type_math_json'] ?? 'Nothing',
        value: json['value']?.toString(),
      );
}

class BeamGoalModel {
  BeamGoalModel({
    required this.goalPrefix,
    required this.target,
    required this.targetMathJson,
    required this.hyps,
    this.userName,
  });

  final String? userName;
  final String goalPrefix;
  final String target;
  final dynamic targetMathJson;
  final List<BeamGoalHypModel> hyps;

  factory BeamGoalModel.fromJson(Map<String, dynamic> json) => BeamGoalModel(
        userName: json['userName']?.toString(),
        goalPrefix: (json['goalPrefix'] ?? '⊢ ').toString(),
        target: (json['target'] ?? '').toString(),
        targetMathJson: json['target_math_json'] ?? 'Nothing',
        hyps: ((json['hyps'] as List?) ?? const [])
            .map((e) => BeamGoalHypModel.fromJson(Map<String, dynamic>.from(e as Map)))
            .toList(),
      );
}

class KernelDiagnostic {
  KernelDiagnostic({
    required this.line,
    required this.col,
    required this.severity,
    required this.message,
    this.fitchLineId,
  });

  final int line;
  final int col;
  final String severity;
  final String message;
  final String? fitchLineId;

  factory KernelDiagnostic.fromJson(Map<String, dynamic> json) => KernelDiagnostic(
        line: (json['line'] as num?)?.toInt() ?? 0,
        col: (json['col'] as num?)?.toInt() ?? 0,
        severity: (json['severity'] ?? 'error').toString(),
        message: (json['message'] ?? '').toString(),
        fitchLineId: json['fitch_line_id']?.toString(),
      );
}

class VerificationResultModel {
  VerificationResultModel({
    required this.verified,
    required this.kernelAvailable,
    required this.elapsedMs,
    required this.axioms,
    required this.constructive,
    required this.diagnostics,
    required this.goals,
    required this.goalSummary,
    required this.errorReason,
  });

  final bool verified;
  final bool kernelAvailable;
  final int elapsedMs;
  final List<String> axioms;
  final bool constructive;
  final List<KernelDiagnostic> diagnostics;
  final List<BeamGoalModel> goals;
  final String goalSummary;
  final String errorReason;

  factory VerificationResultModel.fromJson(Map<String, dynamic> json) {
    final ps = Map<String, dynamic>.from((json['proof_state'] as Map?) ?? const {});
    return VerificationResultModel(
      verified: json['verified'] == true,
      kernelAvailable: json['kernel_available'] == true,
      elapsedMs: (json['elapsed_ms'] as num?)?.toInt() ?? 0,
      axioms: ((json['axioms'] as List?) ?? const []).map((e) => e.toString()).toList(),
      constructive: json['constructive'] == true,
      diagnostics: ((json['diagnostics'] as List?) ?? const [])
          .map((e) => KernelDiagnostic.fromJson(Map<String, dynamic>.from(e as Map)))
          .toList(),
      goals: ((ps['goals'] as List?) ?? const [])
          .map((e) => BeamGoalModel.fromJson(Map<String, dynamic>.from(e as Map)))
          .toList(),
      goalSummary: (json['goal_summary'] ?? '').toString(),
      errorReason: (json['error_reason'] ?? '').toString(),
    );
  }
}

class ProofNodeModel {
  ProofNodeModel({
    required this.stateId,
    required this.sequentId,
    required this.op,
    required this.visits,
    required this.valueSum,
    required this.childrenIds,
    required this.sheet,
    required this.leanBody,
    this.parentId,
    this.verification,
  });

  final String stateId;
  final String sequentId;
  final String? parentId;
  final List<dynamic> op;
  final int visits;
  final double valueSum;
  final List<String> childrenIds;
  final SheetModel sheet;
  final String leanBody;
  final VerificationResultModel? verification;

  double get qValue => visits > 0 ? (valueSum / visits) : 0.5;

  Map<String, dynamic> toJson() => {
        'state_id': stateId,
        'sequent_id': sequentId,
        'parent_id': parentId,
        'op': op,
        'visits': visits,
        'value_sum': valueSum,
        'children_ids': childrenIds,
        'sheet': sheet.toJson(),
        'lean_body': leanBody,
      };

  factory ProofNodeModel.fromJson(Map<String, dynamic> json) => ProofNodeModel(
        stateId: (json['state_id'] ?? '').toString(),
        sequentId: (json['sequent_id'] ?? '').toString(),
        parentId: json['parent_id']?.toString(),
        op: List<dynamic>.from((json['op'] as List?) ?? const ['@init']),
        visits: (json['visits'] as num?)?.toInt() ?? 0,
        valueSum: (json['value_sum'] as num?)?.toDouble() ?? 0.0,
        childrenIds: ((json['children_ids'] as List?) ?? const []).map((e) => e.toString()).toList(),
        sheet: json['sheet'] is Map
            ? SheetModel.fromJson(Map<String, dynamic>.from(json['sheet'] as Map))
            : SheetModel.empty(),
        leanBody: (json['lean_body'] ?? '').toString(),
        verification: json['verification'] is Map
            ? VerificationResultModel.fromJson(Map<String, dynamic>.from(json['verification'] as Map))
            : null,
      );
}

class SequentModel {
  SequentModel({
    required this.id,
    required this.theory,
    required this.tier,
    required this.title,
    required this.polarity,
    required this.prompt,
    required this.theoremName,
    required this.theoremSignature,
    required this.signatureMathJson,
    required this.challengeSha256,
    required this.replExpression,
    required this.solved,
    this.rootStateId = '',
    this.hints = const [],
    this.starterLean = '',
    this.starterSheet,
  });

  final String id;
  final String theory;
  final int tier;
  final String title;
  final String polarity;
  final String prompt;
  final String theoremName;
  final String theoremSignature;
  final dynamic signatureMathJson;
  final String challengeSha256;
  final String replExpression;
  bool solved;
  final String rootStateId;
  final List<String> hints;
  final String starterLean;
  final SheetModel? starterSheet;

  factory SequentModel.fromJson(Map<String, dynamic> json) => SequentModel(
        id: (json['id'] ?? '').toString(),
        theory: (json['theory'] ?? 'Fitch Logic').toString(),
        tier: (json['tier'] as num?)?.toInt() ?? 1,
        title: (json['title'] ?? '').toString(),
        polarity: (json['polarity'] ?? 'prove').toString(),
        prompt: (json['prompt'] ?? '').toString(),
        theoremName: (json['theorem_name'] ?? '').toString(),
        theoremSignature: (json['theorem_signature'] ?? '').toString(),
        signatureMathJson: json['signature_math_json'] ?? 'Nothing',
        challengeSha256: (json['challenge_sha256'] ?? '').toString(),
        replExpression: (json['repl_expression'] ?? '').toString(),
        solved: json['solved'] == true,
        rootStateId: (json['root_state_id'] ?? '').toString(),
        hints: ((json['hints'] as List?) ?? const []).map((e) => e.toString()).toList(),
        starterLean: (json['starter_lean'] ?? '').toString(),
        starterSheet: json['starter_sheet'] is Map
            ? SheetModel.fromJson(Map<String, dynamic>.from(json['starter_sheet'] as Map))
            : null,
      );
}

class AlgebraPod {
  AlgebraPod({
    required this.title,
    required this.mathJson,
    required this.latex,
    required this.text,
  });

  final String title;
  final dynamic mathJson;
  final String latex;
  final String text;

  factory AlgebraPod.fromJson(Map<String, dynamic> json) => AlgebraPod(
        title: (json['title'] ?? '').toString(),
        mathJson: json['math_json'] ?? 'Nothing',
        latex: (json['latex'] ?? '').toString(),
        text: (json['text'] ?? '').toString(),
      );
}

class PlotSeries {
  PlotSeries({
    required this.label,
    required this.colorHex,
    required this.mathJson,
    required this.points,
  });

  final String label;
  final String colorHex;
  final dynamic mathJson;
  final List<List<double>?> points;

  factory PlotSeries.fromJson(Map<String, dynamic> json) {
    final raw = (json['points'] as List?) ?? const [];
    final pts = raw.map<List<double>?>((p) {
      if (p is List && p.length >= 2) {
        return [(p[0] as num).toDouble(), (p[1] as num).toDouble()];
      }
      return null;
    }).toList();
    return PlotSeries(
      label: (json['label'] ?? '').toString(),
      colorHex: (json['color'] ?? '#38bdf8').toString(),
      mathJson: json['math_json'],
      points: pts,
    );
  }
}

class AlgebraEvalResult {
  AlgebraEvalResult({
    required this.expression,
    required this.val4,
    required this.pods,
    required this.primaryVar,
    required this.sliderVars,
    required this.suggestedLeanStep,
    required this.xMin,
    required this.xMax,
    required this.series,
    this.wPos,
    this.wNeg,
    this.counterexample,
  });

  final String expression;
  final String val4;
  final Map<String, String>? wPos;
  final Map<String, String>? wNeg;
  final List<AlgebraPod> pods;
  final String primaryVar;
  final List<String> sliderVars;
  final String suggestedLeanStep;
  final double xMin;
  final double xMax;
  final List<PlotSeries> series;
  final Map<String, dynamic>? counterexample;

  factory AlgebraEvalResult.fromJson(Map<String, dynamic> json) {
    final plot = Map<String, dynamic>.from((json['plot'] as Map?) ?? const {});
    return AlgebraEvalResult(
      expression: (json['expression'] ?? '').toString(),
      val4: (json['val4'] ?? 'N').toString(),
      wPos: SheetCellModel._parseWitness(json['w_pos']),
      wNeg: SheetCellModel._parseWitness(json['w_neg']),
      pods: ((json['pods'] as List?) ?? const [])
          .map((e) => AlgebraPod.fromJson(Map<String, dynamic>.from(e as Map)))
          .toList(),
      primaryVar: (json['primary_var'] ?? 'x').toString(),
      sliderVars: ((json['slider_vars'] as List?) ?? const []).map((e) => e.toString()).toList(),
      suggestedLeanStep: (json['suggested_lean_step'] ?? '').toString(),
      xMin: (plot['x_min'] as num?)?.toDouble() ?? -8.0,
      xMax: (plot['x_max'] as num?)?.toDouble() ?? 8.0,
      series: ((plot['series'] as List?) ?? const [])
          .map((e) => PlotSeries.fromJson(Map<String, dynamic>.from(e as Map)))
          .toList(),
      counterexample: json['counterexample'] is Map
          ? Map<String, dynamic>.from(json['counterexample'] as Map)
          : null,
    );
  }
}

class SolutionCardModel {
  SolutionCardModel({
    required this.id,
    required this.authorLabel,
    required this.solverCount,
    required this.leanBody,
    required this.sheet,
    required this.metrics,
    required this.commentary,
    required this.clearRating,
    required this.cleverRating,
    required this.mmrScore,
    required this.rawVotes,
    required this.viewerVotes,
  });

  final String id;
  final String authorLabel;
  final int solverCount;
  final String leanBody;
  final SheetModel? sheet;
  final Map<String, dynamic> metrics;
  final String commentary;
  final double clearRating;
  final double cleverRating;
  final double mmrScore;
  final Map<String, int> rawVotes;
  final Map<String, dynamic> viewerVotes;

  factory SolutionCardModel.fromJson(Map<String, dynamic> json) {
    final matched = Map<String, dynamic>.from((json['matched_ratings'] as Map?) ?? const {});
    final rawV = Map<String, dynamic>.from((json['raw_votes'] as Map?) ?? const {});
    return SolutionCardModel(
      id: (json['id'] ?? '').toString(),
      authorLabel: (json['author_label'] ?? 'Solver').toString(),
      solverCount: (json['solver_count'] as num?)?.toInt() ?? 1,
      leanBody: (json['lean_body'] ?? '').toString(),
      sheet: json['sheet'] is Map
          ? SheetModel.fromJson(Map<String, dynamic>.from(json['sheet'] as Map))
          : null,
      metrics: Map<String, dynamic>.from((json['metrics'] as Map?) ?? const {}),
      commentary: (json['commentary'] ?? '').toString(),
      clearRating: (matched['clear'] as num?)?.toDouble() ?? 0.5,
      cleverRating: (matched['clever'] as num?)?.toDouble() ?? 0.5,
      mmrScore: (matched['mmr_score'] as num?)?.toDouble() ?? 0.0,
      rawVotes: rawV.map((k, v) => MapEntry(k, (v as num?)?.toInt() ?? 0)),
      viewerVotes: Map<String, dynamic>.from((json['viewer_votes'] as Map?) ?? const {}),
    );
  }
}

class SolutionsResponseModel {
  SolutionsResponseModel({
    required this.unlocked,
    required this.solutions,
    required this.rankingEngine,
    required this.localDensity,
    this.message = '',
  });

  final bool unlocked;
  final List<SolutionCardModel> solutions;
  final String rankingEngine;
  final double localDensity;
  final String message;

  factory SolutionsResponseModel.fromJson(Map<String, dynamic> json) => SolutionsResponseModel(
        unlocked: json['unlocked'] == true,
        solutions: ((json['solutions'] as List?) ?? const [])
            .map((e) => SolutionCardModel.fromJson(Map<String, dynamic>.from(e as Map)))
            .toList(),
        rankingEngine: (json['ranking_engine'] ?? 'RACE-LSH-KDE + RM3 + MMR').toString(),
        localDensity: (json['local_neighborhood_density'] as num?)?.toDouble() ?? 0.0,
        message: (json['message'] ?? '').toString(),
      );
}
