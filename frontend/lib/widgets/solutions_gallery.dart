import 'package:flutter/material.dart';

import '../models/models.dart';
import '../services/api_client.dart';
import 'math_view.dart';

/// Post-Solve Solutions Pane ranked via RACE + RM3 + MMR across `Clear` and `Clever`.
/// Unlocks only after Lean 4 kernel verification (`0 sorry`, standard axioms).
/// Supports per-card Option A Fitch Sheet (`MathJsonView` rows) <-> Lean 4 view.
class SolutionsGalleryPane extends StatefulWidget {
  const SolutionsGalleryPane({
    super.key,
    required this.api,
    required this.sequent,
    required this.refreshTick,
  });

  final MathWarsApiClient api;
  final SequentModel sequent;
  final int refreshTick;

  @override
  State<SolutionsGalleryPane> createState() => _SolutionsGalleryPaneState();
}

class _SolutionsGalleryPaneState extends State<SolutionsGalleryPane> {
  SolutionsResponseModel? _gallery;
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
    if (oldWidget.sequent.id != widget.sequent.id ||
        oldWidget.refreshTick != widget.refreshTick) {
      _load();
    }
  }

  Future<void> _load() async {
    setState(() => _loading = true);
    try {
      final res = await widget.api.getSolutions(
        sequentId: widget.sequent.id,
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

  Future<void> _explain(SolutionCardModel sol) async {
    try {
      final ann = await widget.api.annotateProof(
        sequentId: widget.sequent.id,
        leanBody: sol.leanBody,
      );
      if (!mounted) return;
      setState(() => _annotations[sol.id] = ann);
    } catch (_) {}
  }

  Widget _buildReadOnlySheet(SheetModel sheet) {
    const barColors = [Color(0xFF38BDF8), Color(0xFFA78BFA), Color(0xFF34D399)];
    return Column(
      crossAxisAlignment: CrossAxisAlignment.start,
      children: [
        for (final c in sheet.cells)
          if (c.role != 'domain')
            Padding(
              padding: const EdgeInsets.symmetric(vertical: 2),
              child: Row(
                children: [
                  for (var d = 0; d <= c.depth; d++)
                    Container(
                      width: 8,
                      height: 20,
                      margin: const EdgeInsets.only(right: 2),
                      decoration: BoxDecoration(
                        border: Border(
                          left: BorderSide(color: barColors[d % barColors.length], width: 2),
                        ),
                      ),
                    ),
                  if (c.label.isNotEmpty)
                    Padding(
                      padding: const EdgeInsets.only(right: 6),
                      child: Text(
                        '${c.label}:',
                        style: const TextStyle(
                          fontFamily: 'JetBrains Mono',
                          fontSize: 11,
                          color: Color(0xFF38BDF8),
                        ),
                      ),
                    ),
                  Expanded(
                    child: MathJsonView(
                      c.mathJson,
                      fontSize: 12.5,
                      color: c.role == 'hypothesis'
                          ? const Color(0xFF93C5FD)
                          : const Color(0xFFE2E8F0),
                    ),
                  ),
                  const SizedBox(width: 8),
                  Text(
                    c.rule,
                    style: const TextStyle(
                      fontFamily: 'JetBrains Mono',
                      fontSize: 10.5,
                      color: Color(0xFFFBBF24),
                    ),
                  ),
                ],
              ),
            ),
      ],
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
                    : 'Verify a Lean 4 proof (0 sorry) to unlock Solutions.',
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
                      ButtonSegment(value: 'clear', label: Text('Clear')),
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
                      fontFamily: 'JetBrains Mono',
                      fontSize: 10.5,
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
        Expanded(
          child: ListView.builder(
            padding: const EdgeInsets.all(12),
            itemCount: g.solutions.length,
            itemBuilder: (context, idx) {
              final sol = g.solutions[idx];
              final ann = _annotations[sol.id];
              final showFitch = _fitchViewIds.contains(sol.id) && sol.sheet != null;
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
                          'Clear ${(sol.clearRating * 100).round()}% · Clever ${(sol.cleverRating * 100).round()}%',
                          style: const TextStyle(
                            fontFamily: 'JetBrains Mono',
                            fontSize: 11,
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
                          ? _buildReadOnlySheet(sol.sheet!)
                          : SelectableText(
                              sol.leanBody,
                              style: const TextStyle(
                                fontFamily: 'JetBrains Mono',
                                fontFamilyFallback: ['Noto Sans Math'],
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
                          onPressed: () => _vote(sol.id, 'clear'),
                          child: Text('Clear (${sol.rawVotes['clear'] ?? 0})'),
                        ),
                        OutlinedButton(
                          onPressed: () => _vote(sol.id, 'clever'),
                          child: Text('Clever (${sol.rawVotes['clever'] ?? 0})'),
                        ),
                        if (sol.sheet != null)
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
                            child: Text(showFitch ? 'Lean 4' : 'Fitch Sheet'),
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
