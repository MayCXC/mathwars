/// Core data models for MathWars Flutter client.
library;

String leanExprToLatex(String expr) {
  var s = expr.trim();
  if (s.isEmpty) return '';
  s = s.replaceAll(RegExp(r'\bNat\b'), r'\mathbb{N}');
  s = s.replaceAll(RegExp(r'\bInt\b'), r'\mathbb{Z}');
  s = s.replaceAll(RegExp(r'\bRat\b'), r'\mathbb{Q}');
  s = s.replaceAll(RegExp(r'\bReal\b'), r'\mathbb{R}');
  const pairs = <List<String>>[
    ['↔', r' \leftrightarrow '],
    ['<->', r' \leftrightarrow '],
    ['→', r' \to '],
    ['->', r' \to '],
    ['∀', r'\forall '],
    ['∃', r'\exists '],
    ['∧', r' \land '],
    [r'/\', r' \land '],
    ['∨', r' \lor '],
    [r'\/', r' \lor '],
    ['¬', r'\neg '],
    ['≤', r' \le '],
    ['<=', r' \le '],
    ['≥', r' \ge '],
    ['>=', r' \ge '],
    ['≠', r' \ne '],
    ['!=', r' \ne '],
    ['∣', r' \mid '],
    ['ℕ', r'\mathbb{N}'],
    ['ℤ', r'\mathbb{Z}'],
    ['ℚ', r'\mathbb{Q}'],
    ['ℝ', r'\mathbb{R}'],
    ['False', r'\bot'],
    ['True', r'\top'],
    ['*', r' \cdot '],
  ];
  for (final pair in pairs) {
    s = s.replaceAll(pair[0], pair[1]);
  }
  s = s.replaceAllMapped(RegExp(r'\^([A-Za-z0-9]+)'), (m) => '^{${m[1]}}');
  return s.replaceAll(RegExp(r'\s+'), ' ').trim();
}

sealed class FitchNode {
  String get id;
  Map<String, dynamic> toJson();

  static FitchNode fromJson(Map<String, dynamic> json) {
    if (json['node_type'] == 'scope' || json.containsKey('items')) {
      return FitchScope.fromJson(json);
    }
    return FitchLine.fromJson(json);
  }
}

class FitchLine extends FitchNode {
  FitchLine({
    required this.id,
    required this.formula,
    this.rule = 'Tactic',
    this.label = '',
    List<String>? refs,
    this.kind = 'step',
    this.tactic = '',
    this.latex = '',
  }) : refs = refs ?? <String>[];

  @override
  final String id;
  String formula;
  String rule;
  String label;
  List<String> refs;
  String kind; // premise | assumption | step | calc | goal
  String tactic;
  String latex;

  String get displayLatex => latex.isNotEmpty ? latex : leanExprToLatex(formula);

  @override
  Map<String, dynamic> toJson() => {
        'node_type': 'line',
        'id': id,
        'label': label,
        'formula': formula,
        'latex': displayLatex,
        'rule': rule,
        'refs': refs,
        'kind': kind,
        'tactic': tactic,
      };

  factory FitchLine.fromJson(Map<String, dynamic> json) => FitchLine(
        id: (json['id'] ?? 'l0').toString(),
        formula: (json['formula'] ?? '').toString(),
        rule: (json['rule'] ?? 'Tactic').toString(),
        label: (json['label'] ?? '').toString(),
        refs: ((json['refs'] as List?) ?? const []).map((e) => e.toString()).toList(),
        kind: (json['kind'] ?? 'step').toString(),
        tactic: (json['tactic'] ?? '').toString(),
        latex: (json['latex'] ?? '').toString(),
      );
}

class FitchScope extends FitchNode {
  FitchScope({
    required this.id,
    this.kind = 'root',
    this.title = '',
    this.splitExpr = '',
    List<FitchLine>? assumptions,
    List<FitchNode>? items,
  })  : assumptions = assumptions ?? <FitchLine>[],
        items = items ?? <FitchNode>[];

  @override
  final String id;
  String kind;
  String title;
  String splitExpr;
  List<FitchLine> assumptions;
  List<FitchNode> items;

  @override
  Map<String, dynamic> toJson() => {
        'node_type': 'scope',
        'id': id,
        'kind': kind,
        'title': title,
        'split_expr': splitExpr,
        'assumptions': assumptions.map((a) => a.toJson()).toList(),
        'items': items.map((it) => it.toJson()).toList(),
      };

  factory FitchScope.fromJson(Map<String, dynamic> json) => FitchScope(
        id: (json['id'] ?? 's0').toString(),
        kind: (json['kind'] ?? 'root').toString(),
        title: (json['title'] ?? '').toString(),
        splitExpr: (json['split_expr'] ?? '').toString(),
        assumptions: ((json['assumptions'] as List?) ?? const [])
            .map((e) => FitchLine.fromJson(Map<String, dynamic>.from(e as Map)))
            .toList(),
        items: ((json['items'] as List?) ?? const [])
            .map((e) => FitchNode.fromJson(Map<String, dynamic>.from(e as Map)))
            .toList(),
      );
}

class KataModel {
  KataModel({
    required this.id,
    required this.world,
    required this.kyu,
    required this.title,
    required this.polarity,
    required this.prompt,
    required this.theoremName,
    required this.theoremSignature,
    required this.challengeSha256,
    required this.replExpression,
    required this.solved,
    this.hints = const [],
    this.starterLean = '',
    this.starterFitch,
  });

  final String id;
  final String world;
  final int kyu;
  final String title;
  final String polarity;
  final String prompt;
  final String theoremName;
  final String theoremSignature;
  final String challengeSha256;
  final String replExpression;
  bool solved;
  final List<String> hints;
  final String starterLean;
  final FitchScope? starterFitch;

  factory KataModel.fromJson(Map<String, dynamic> json) => KataModel(
        id: (json['id'] ?? '').toString(),
        world: (json['world'] ?? 'Fitch Logic').toString(),
        kyu: (json['kyu'] as num?)?.toInt() ?? 8,
        title: (json['title'] ?? '').toString(),
        polarity: (json['polarity'] ?? 'prove').toString(),
        prompt: (json['prompt'] ?? '').toString(),
        theoremName: (json['theorem_name'] ?? '').toString(),
        theoremSignature: (json['theorem_signature'] ?? '').toString(),
        challengeSha256: (json['challenge_sha256'] ?? '').toString(),
        replExpression: (json['repl_expression'] ?? '').toString(),
        solved: json['solved'] == true,
        hints: ((json['hints'] as List?) ?? const []).map((e) => e.toString()).toList(),
        starterLean: (json['starter_lean'] ?? '').toString(),
        starterFitch: json['starter_fitch'] is Map
            ? FitchScope.fromJson(Map<String, dynamic>.from(json['starter_fitch'] as Map))
            : null,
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
    required this.goalSummary,
    required this.errorReason,
  });

  final bool verified;
  final bool kernelAvailable;
  final int elapsedMs;
  final List<String> axioms;
  final bool constructive;
  final List<KernelDiagnostic> diagnostics;
  final String goalSummary;
  final String errorReason;

  factory VerificationResultModel.fromJson(Map<String, dynamic> json) => VerificationResultModel(
        verified: json['verified'] == true,
        kernelAvailable: json['kernel_available'] == true,
        elapsedMs: (json['elapsed_ms'] as num?)?.toInt() ?? 0,
        axioms: ((json['axioms'] as List?) ?? const []).map((e) => e.toString()).toList(),
        constructive: json['constructive'] == true,
        diagnostics: ((json['diagnostics'] as List?) ?? const [])
            .map((e) => KernelDiagnostic.fromJson(Map<String, dynamic>.from(e as Map)))
            .toList(),
        goalSummary: (json['goal_summary'] ?? '').toString(),
        errorReason: (json['error_reason'] ?? '').toString(),
      );
}

class AlgebraPod {
  AlgebraPod({required this.title, required this.latex, required this.text});

  final String title;
  final String latex;
  final String text;

  factory AlgebraPod.fromJson(Map<String, dynamic> json) => AlgebraPod(
        title: (json['title'] ?? '').toString(),
        latex: (json['latex'] ?? '').toString(),
        text: (json['text'] ?? '').toString(),
      );
}

class PlotSeries {
  PlotSeries({required this.label, required this.colorHex, required this.points});

  final String label;
  final String colorHex;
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
      points: pts,
    );
  }
}

class AlgebraEvalResult {
  AlgebraEvalResult({
    required this.expression,
    required this.pods,
    required this.sliderVars,
    required this.suggestedLeanStep,
    required this.xMin,
    required this.xMax,
    required this.series,
    this.counterexample,
  });

  final String expression;
  final List<AlgebraPod> pods;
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
      pods: ((json['pods'] as List?) ?? const [])
          .map((e) => AlgebraPod.fromJson(Map<String, dynamic>.from(e as Map)))
          .toList(),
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

class GallerySolution {
  GallerySolution({
    required this.id,
    required this.authorLabel,
    required this.solverCount,
    required this.leanBody,
    required this.fitchTree,
    required this.metrics,
    required this.commentary,
    required this.bestPracticeRating,
    required this.cleverRating,
    required this.mmrScore,
    required this.rawVotes,
    required this.viewerVotes,
  });

  final String id;
  final String authorLabel;
  final int solverCount;
  final String leanBody;
  final FitchScope fitchTree;
  final Map<String, dynamic> metrics;
  final String commentary;
  final double bestPracticeRating;
  final double cleverRating;
  final double mmrScore;
  final Map<String, int> rawVotes;
  final Map<String, dynamic> viewerVotes;

  factory GallerySolution.fromJson(Map<String, dynamic> json) {
    final matched = Map<String, dynamic>.from((json['matched_ratings'] as Map?) ?? const {});
    final rawV = Map<String, dynamic>.from((json['raw_votes'] as Map?) ?? const {});
    return GallerySolution(
      id: (json['id'] ?? '').toString(),
      authorLabel: (json['author_label'] ?? 'Solver').toString(),
      solverCount: (json['solver_count'] as num?)?.toInt() ?? 1,
      leanBody: (json['lean_body'] ?? '').toString(),
      fitchTree: FitchScope.fromJson(Map<String, dynamic>.from((json['fitch_tree'] as Map?) ?? const {})),
      metrics: Map<String, dynamic>.from((json['metrics'] as Map?) ?? const {}),
      commentary: (json['commentary'] ?? '').toString(),
      bestPracticeRating: (matched['best_practice'] as num?)?.toDouble() ?? 0.5,
      cleverRating: (matched['clever'] as num?)?.toDouble() ?? 0.5,
      mmrScore: (matched['mmr_score'] as num?)?.toDouble() ?? 0.0,
      rawVotes: rawV.map((k, v) => MapEntry(k, (v as num?)?.toInt() ?? 0)),
      viewerVotes: Map<String, dynamic>.from((json['viewer_votes'] as Map?) ?? const {}),
    );
  }
}

class GalleryResponse {
  GalleryResponse({
    required this.unlocked,
    required this.solutions,
    required this.rankingEngine,
    required this.localDensity,
    this.message = '',
  });

  final bool unlocked;
  final List<GallerySolution> solutions;
  final String rankingEngine;
  final double localDensity;
  final String message;

  factory GalleryResponse.fromJson(Map<String, dynamic> json) => GalleryResponse(
        unlocked: json['unlocked'] == true,
        solutions: ((json['solutions'] as List?) ?? const [])
            .map((e) => GallerySolution.fromJson(Map<String, dynamic>.from(e as Map)))
            .toList(),
        rankingEngine: (json['ranking_engine'] ?? 'RACE-LSH-KDE + RM3 + MMR').toString(),
        localDensity: (json['local_neighborhood_density'] as num?)?.toDouble() ?? 0.0,
        message: (json['message'] ?? '').toString(),
      );
}
