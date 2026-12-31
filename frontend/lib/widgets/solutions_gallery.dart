import 'package:flutter/material.dart';

import '../models/models.dart';
import '../services/api_client.dart';
import 'math_view.dart';

/// Codewars-style Post-Solve Solutions Gallery ranked via RACE + RM3 + MMR.
/// Unlocks only after Lean 4 kernel verification (0 sorry, standard axioms).
/// Supports per-card Fitch Box <-> Raw Lean 4 rendering so humans can read
/// agent-submitted Lean proofs visually.
class SolutionsGalleryPane extends StatefulWidget {
  const SolutionsGalleryPane({
    super.key,
    required this.api,
    required this.kata,
    required this.refreshTick,
  });

  final MathWarsApiClient api;
  final KataModel kata;
  final int refreshTick;

  @override
  State<SolutionsGalleryPane> createState() => _SolutionsGalleryPaneState();
}

class _SolutionsGalleryPaneState extends State<SolutionsGalleryPane> {
  GalleryResponse? _gallery;
  String _axis = 'balanced';
  double _mmrLambda = 0.72;
  bool _loading = false;
  final Set<String> _fitchViewIds = {};
  final Map<String, Map<String, dynamic>> _annotations = {};

  @override
  void initState() {
    super.initState();
    _load();
  }

  @override
  void didUpdateWidget(covariant SolutionsGalleryPane oldWidget) {
    super.didUpdateWidget(oldWidget);
    if (oldWidget.kata.id != widget.kata.id || oldWidget.refreshTick != widget.refreshTick) {
      _load();
    }
  }

  Future<void> _load() async {
    setState(() => _loading = true);
    try {
      final res = await widget.api.getSolutions(
        kataId: widget.kata.id,
        axis: _axis,
        mmrLambda: _mmrLambda,
      );
      if (!mounted) return;
      setState(() {
        _gallery = res;
        _loading = false;
      });
    } catch (_) {
      if (!mounted) return;
      setState(() => _loading = false);
    }
  }

  Future<void> _vote(String solutionId, String axis) async {
    await widget.api.voteSolution(solutionId: solutionId, axis: axis, value: 1.0);
    await _load();
  }

  Future<void> _explain(GallerySolution sol) async {
    try {
      final ann = await widget.api.annotateProof(kataId: widget.kata.id, leanBody: sol.leanBody);
      if (!mounted) return;
      setState(() => _annotations[sol.id] = ann);
    } catch (_) {}
  }

  Widget _buildReadOnlyFitch(FitchScope scope, int depth) {
    const barColors = [Color(0xFF38BDF8), Color(0xFFA78BFA), Color(0xFF34D399)];
    final color = barColors[depth % barColors.length];
    return Container(
      margin: EdgeInsets.only(left: depth == 0 ? 0 : 12, top: 3, bottom: 3),
      padding: const EdgeInsets.only(left: 8, top: 2, bottom: 2),
      decoration: BoxDecoration(border: Border(left: BorderSide(color: color, width: 2))),
      child: Column(
        crossAxisAlignment: CrossAxisAlignment.start,
        children: [
          for (final a in scope.assumptions)
            Padding(
              padding: const EdgeInsets.symmetric(vertical: 2),
              child: MathView(
                a.displayLatex,
                fontSize: 12.5,
                color: const Color(0xFF93C5FD),
              ),
            ),
          if (scope.assumptions.isNotEmpty)
            Container(height: 1, margin: const EdgeInsets.symmetric(vertical: 2), color: color.withValues(alpha: 0.5)),
          for (final it in scope.items)
            if (it is FitchScope)
              _buildReadOnlyFitch(it, depth + 1)
            else if (it is FitchLine)
              Padding(
                padding: const EdgeInsets.symmetric(vertical: 2),
                child: Row(
                  children: [
                    Expanded(
                      child: MathView(
                        it.displayLatex,
                        fontSize: 12.5,
                        color: const Color(0xFFE2E8F0),
                      ),
                    ),
                    const SizedBox(width: 8),
                    Text(
                      it.rule,
                      style: const TextStyle(
                        fontFamily: 'monospace',
                        fontSize: 11,
                        color: Color(0xFFFBBF24),
                      ),
                    ),
                  ],
                ),
              ),
        ],
      ),
    );
  }

  @override
  Widget build(BuildContext context) {
    final g = _gallery;
    if (_loading && g == null) {
      return const Center(child: CircularProgressIndicator());
    }
    if (g == null || !g.unlocked) {
      return Center(
        child: Padding(
          padding: const EdgeInsets.all(24),
          child: Column(
            mainAxisSize: MainAxisSize.min,
            children: [
              const Icon(Icons.lock_outline, size: 32, color: Color(0xFF64748B)),
              const SizedBox(height: 10),
              Text(
                g?.message.isNotEmpty == true
                    ? g!.message
                    : 'Verify a Lean 4 proof (0 sorry) to unlock the Solutions Gallery.',
                textAlign: TextAlign.center,
                style: const TextStyle(fontSize: 13, color: Color(0xFF94A3B8)),
              ),
            ],
          ),
        ),
      );
    }

    return Column(
      crossAxisAlignment: CrossAxisAlignment.stretch,
      children: [
        // Axis + MMR Diversity Controls
        Container(
          padding: const EdgeInsets.all(12),
          decoration: const BoxDecoration(
            color: Color(0xFF131822),
            border: Border(bottom: BorderSide(color: Color(0xFF1F2736))),
          ),
          child: Column(
            crossAxisAlignment: CrossAxisAlignment.start,
            children: [
              Row(
                children: [
                  SegmentedButton<String>(
                    segments: const [
                      ButtonSegment(value: 'balanced', label: Text('Balanced')),
                      ButtonSegment(value: 'best_practice', label: Text('Best Practice')),
                      ButtonSegment(value: 'clever', label: Text('Clever')),
                    ],
                    selected: {_axis},
                    onSelectionChanged: (s) {
                      setState(() => _axis = s.first);
                      _load();
                    },
                  ),
                  const Spacer(),
                  Text(
                    g.rankingEngine,
                    style: const TextStyle(
                      fontFamily: 'monospace',
                      fontSize: 11,
                      color: Color(0xFF64748B),
                    ),
                  ),
                ],
              ),
              const SizedBox(height: 6),
              Row(
                children: [
                  Text(
                    'MMR Relevance / Diversity (λ = ${_mmrLambda.toStringAsFixed(2)})',
                    style: const TextStyle(fontSize: 11.5, color: Color(0xFF94A3B8)),
                  ),
                  Expanded(
                    child: Slider(
                      value: _mmrLambda,
                      min: 0.2,
                      max: 1.0,
                      divisions: 16,
                      onChanged: (v) => setState(() => _mmrLambda = v),
                      onChangeEnd: (_) => _load(),
                    ),
                  ),
                ],
              ),
            ],
          ),
        ),

        // Canonical Grouped Solution Cards
        Expanded(
          child: ListView.builder(
            padding: const EdgeInsets.all(12),
            itemCount: g.solutions.length,
            itemBuilder: (context, idx) {
              final sol = g.solutions[idx];
              final ann = _annotations[sol.id];
              final showFitch = _fitchViewIds.contains(sol.id);
              final constructive = sol.metrics['constructive'] == true;
              final steps = sol.metrics['step_count'] ?? 0;

              return Container(
                margin: const EdgeInsets.only(bottom: 12),
                padding: const EdgeInsets.all(12),
                decoration: BoxDecoration(
                  color: const Color(0xFF131822),
                  borderRadius: BorderRadius.circular(8),
                  border: Border.all(color: const Color(0xFF1F2736)),
                ),
                child: Column(
                  crossAxisAlignment: CrossAxisAlignment.start,
                  children: [
                    Row(
                      children: [
                        Text(
                          '#${idx + 1} · ${sol.authorLabel}',
                          style: const TextStyle(fontWeight: FontWeight.w700, fontSize: 13.5),
                        ),
                        const SizedBox(width: 10),
                        Text(
                          '${sol.solverCount} solver${sol.solverCount == 1 ? "" : "s"} · $steps steps · ${constructive ? "Constructive" : "Classical"}',
                          style: const TextStyle(fontSize: 11.5, color: Color(0xFF94A3B8)),
                        ),
                        const Spacer(),
                        Text(
                          'BP ${(sol.bestPracticeRating * 100).round()}% · CL ${(sol.cleverRating * 100).round()}%',
                          style: const TextStyle(
                            fontFamily: 'monospace',
                            fontSize: 11.5,
                            color: Color(0xFF38BDF8),
                          ),
                        ),
                      ],
                    ),
                    if (sol.commentary.isNotEmpty) ...[
                      const SizedBox(height: 4),
                      Text(
                        sol.commentary,
                        style: const TextStyle(fontSize: 12.5, color: Color(0xFFCBD5E1)),
                      ),
                    ],
                    const SizedBox(height: 8),
                    Container(
                      width: double.infinity,
                      padding: const EdgeInsets.all(10),
                      decoration: BoxDecoration(
                        color: const Color(0xFF0B0E14),
                        borderRadius: BorderRadius.circular(6),
                      ),
                      child: showFitch
                          ? _buildReadOnlyFitch(sol.fitchTree, 0)
                          : SelectableText(
                              sol.leanBody,
                              style: const TextStyle(
                                fontFamily: 'monospace',
                                fontSize: 12,
                                height: 1.45,
                                color: Color(0xFFE2E8F0),
                              ),
                            ),
                    ),
                    if (ann != null) ...[
                      const SizedBox(height: 8),
                      Container(
                        padding: const EdgeInsets.all(8),
                        decoration: BoxDecoration(
                          color: const Color(0xFF0F172A),
                          borderRadius: BorderRadius.circular(6),
                        ),
                        child: Text(
                          ann['strategy_summary']?.toString() ?? '',
                          style: const TextStyle(fontSize: 12, color: Color(0xFF93C5FD)),
                        ),
                      ),
                    ],
                    const SizedBox(height: 8),
                    Wrap(
                      spacing: 8,
                      runSpacing: 6,
                      crossAxisAlignment: WrapCrossAlignment.center,
                      children: [
                        OutlinedButton(
                          onPressed: () => _vote(sol.id, 'best_practice'),
                          child: Text('Best Practice (${sol.rawVotes['best_practice'] ?? 0})'),
                        ),
                        OutlinedButton(
                          onPressed: () => _vote(sol.id, 'clever'),
                          child: Text('Clever (${sol.rawVotes['clever'] ?? 0})'),
                        ),
                        TextButton(
                          onPressed: () {
                            setState(() {
                              if (showFitch) {
                                _fitchViewIds.remove(sol.id);
                              } else {
                                _fitchViewIds.add(sol.id);
                              }
                            });
                          },
                          child: Text(showFitch ? 'Raw Lean 4' : 'Fitch View'),
                        ),
                        TextButton(
                          onPressed: () => _explain(sol),
                          child: const Text('Explain'),
                        ),
                      ],
                    ),
                  ],
                ),
              );
            },
          ),
        ),
      ],
    );
  }
}
