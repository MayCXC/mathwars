import 'dart:async';
import 'dart:math' as math;

import 'package:flutter/material.dart';

import '../models/models.dart';
import '../services/api_client.dart';
import 'math_view.dart';

/// Applied Algebra & Exploration REPL:
/// - Desmos-style reactive 2D CustomPainter grapher with pan/zoom and live sliders
/// - WolframAlpha-style SymPy symbolic pods rendered with `SmartMath`
/// - Counterexample probe + one-click "Promote to Fitch Step"
class AlgebraReplPane extends StatefulWidget {
  const AlgebraReplPane({
    super.key,
    required this.api,
    required this.initialExpression,
    required this.onPromoteStep,
  });

  final MathWarsApiClient api;
  final String initialExpression;
  final ValueChanged<String> onPromoteStep;

  @override
  State<AlgebraReplPane> createState() => _AlgebraReplPaneState();
}

class _AlgebraReplPaneState extends State<AlgebraReplPane> {
  late TextEditingController _exprCtrl;
  final Map<String, double> _params = {'a': 1.5, 'b': 1.0, 'c': 1.0, 'k': 1.0};
  AlgebraEvalResult? _result;
  String? _error;
  bool _loading = false;
  double _xMin = -6.0;
  double _xMax = 6.0;
  Timer? _debounce;

  @override
  void initState() {
    super.initState();
    _exprCtrl = TextEditingController(
      text: widget.initialExpression.isNotEmpty ? widget.initialExpression : '2*a*x <= x^2 + a^2',
    );
    _evaluate();
  }

  @override
  void didUpdateWidget(covariant AlgebraReplPane oldWidget) {
    super.didUpdateWidget(oldWidget);
    if (oldWidget.initialExpression != widget.initialExpression &&
        widget.initialExpression.isNotEmpty) {
      _exprCtrl.text = widget.initialExpression;
      _evaluate();
    }
  }

  @override
  void dispose() {
    _debounce?.cancel();
    _exprCtrl.dispose();
    super.dispose();
  }

  void _scheduleEval() {
    _debounce?.cancel();
    _debounce = Timer(const Duration(milliseconds: 220), _evaluate);
  }

  Future<void> _evaluate() async {
    final expr = _exprCtrl.text.trim();
    if (expr.isEmpty) return;
    setState(() {
      _loading = true;
      _error = null;
    });
    try {
      final res = await widget.api.evalAlgebra(
        expression: expr,
        params: _params,
        xMin: _xMin,
        xMax: _xMax,
      );
      if (!mounted) return;
      setState(() {
        _result = res;
        _loading = false;
      });
    } catch (e) {
      if (!mounted) return;
      setState(() {
        _error = e.toString().replaceFirst('Exception: ', '');
        _loading = false;
      });
    }
  }

  void _zoom(double factor) {
    final mid = 0.5 * (_xMin + _xMax);
    final half = 0.5 * (_xMax - _xMin) * factor;
    setState(() {
      _xMin = mid - half.clamp(0.5, 80.0);
      _xMax = mid + half.clamp(0.5, 80.0);
    });
    _scheduleEval();
  }

  @override
  Widget build(BuildContext context) {
    final res = _result;
    return Column(
      crossAxisAlignment: CrossAxisAlignment.stretch,
      children: [
        // REPL Input Bar
        Container(
          padding: const EdgeInsets.all(12),
          decoration: const BoxDecoration(
            color: Color(0xFF131822),
            border: Border(bottom: BorderSide(color: Color(0xFF1F2736))),
          ),
          child: Column(
            crossAxisAlignment: CrossAxisAlignment.start,
            children: [
              const Text(
                'APPLIED ALGEBRA REPL',
                style: TextStyle(
                  fontSize: 11,
                  fontWeight: FontWeight.w700,
                  letterSpacing: 1.0,
                  color: Color(0xFF94A3B8),
                ),
              ),
              const SizedBox(height: 8),
              Row(
                children: [
                  Expanded(
                    child: TextField(
                      controller: _exprCtrl,
                      style: const TextStyle(fontFamily: 'monospace', fontSize: 13),
                      decoration: const InputDecoration(
                        isDense: true,
                        hintText: 'e.g. 2*a*x <= x^2 + a^2 or x^2 + x + 41',
                        border: OutlineInputBorder(),
                        contentPadding: EdgeInsets.symmetric(horizontal: 10, vertical: 8),
                      ),
                      onSubmitted: (_) => _evaluate(),
                    ),
                  ),
                  const SizedBox(width: 6),
                  FilledButton(
                    onPressed: _loading ? null : _evaluate,
                    child: Text(_loading ? '...' : 'Eval'),
                  ),
                ],
              ),
              if (res != null && res.sliderVars.isNotEmpty) ...[
                const SizedBox(height: 8),
                for (final v in res.sliderVars)
                  Row(
                    children: [
                      SizedBox(
                        width: 48,
                        child: Text(
                          '$v = ${(_params[v] ?? 1.0).toStringAsFixed(1)}',
                          style: const TextStyle(fontFamily: 'monospace', fontSize: 11.5),
                        ),
                      ),
                      Expanded(
                        child: Slider(
                          value: (_params[v] ?? 1.0).clamp(-5.0, 5.0),
                          min: -5.0,
                          max: 5.0,
                          divisions: 40,
                          onChanged: (val) {
                            setState(() => _params[v] = val);
                            _scheduleEval();
                          },
                        ),
                      ),
                    ],
                  ),
              ],
            ],
          ),
        ),

        // Pure-Dart CustomPainter Reactive 2D Grapher
        if (res != null && res.series.isNotEmpty)
          Container(
            height: 210,
            decoration: const BoxDecoration(
              color: Color(0xFF090C11),
              border: Border(bottom: BorderSide(color: Color(0xFF1F2736))),
            ),
            child: Stack(
              children: [
                GestureDetector(
                  onHorizontalDragUpdate: (d) {
                    final span = _xMax - _xMin;
                    final shift = -d.delta.dx / 260.0 * span;
                    setState(() {
                      _xMin += shift;
                      _xMax += shift;
                    });
                    _scheduleEval();
                  },
                  child: CustomPaint(
                    size: Size.infinite,
                    painter: _AlgebraPlotPainter(
                      xMin: res.xMin,
                      xMax: res.xMax,
                      series: res.series,
                    ),
                  ),
                ),
                Positioned(
                  right: 8,
                  top: 8,
                  child: Row(
                    children: [
                      _PlotControlBtn(icon: Icons.zoom_in, onTap: () => _zoom(0.65)),
                      const SizedBox(width: 4),
                      _PlotControlBtn(icon: Icons.zoom_out, onTap: () => _zoom(1.5)),
                      const SizedBox(width: 4),
                      _PlotControlBtn(
                        icon: Icons.refresh,
                        onTap: () {
                          setState(() {
                            _xMin = -6.0;
                            _xMax = 6.0;
                          });
                          _evaluate();
                        },
                      ),
                    ],
                  ),
                ),
              ],
            ),
          ),

        // WolframAlpha-style Symbolic Pods + Promote to Fitch Step
        Expanded(
          child: SingleChildScrollView(
            padding: const EdgeInsets.all(12),
            child: Column(
              crossAxisAlignment: CrossAxisAlignment.stretch,
              children: [
                if (_error != null)
                  Text(_error!, style: const TextStyle(color: Color(0xFFF87171), fontSize: 12)),
                if (res != null) ...[
                  for (final pod in res.pods)
                    Container(
                      margin: const EdgeInsets.only(bottom: 8),
                      padding: const EdgeInsets.all(10),
                      decoration: BoxDecoration(
                        color: pod.title == 'Counterexample Found'
                            ? const Color(0xFF2B1218)
                            : const Color(0xFF131822),
                        borderRadius: BorderRadius.circular(6),
                        border: Border.all(
                          color: pod.title == 'Counterexample Found'
                              ? const Color(0xFFF472B6)
                              : const Color(0xFF1F2736),
                        ),
                      ),
                      child: Column(
                        crossAxisAlignment: CrossAxisAlignment.start,
                        children: [
                          Text(
                            pod.title,
                            style: const TextStyle(
                              fontSize: 11,
                              fontWeight: FontWeight.w600,
                              color: Color(0xFF94A3B8),
                            ),
                          ),
                          const SizedBox(height: 5),
                          MathView(
                            pod.latex,
                            fontSize: 14,
                            color: const Color(0xFFF8FAFC),
                            copyable: true,
                          ),
                        ],
                      ),
                    ),
                  if (res.suggestedLeanStep.isNotEmpty)
                    OutlinedButton.icon(
                      onPressed: () => widget.onPromoteStep(res.suggestedLeanStep),
                      icon: const Icon(Icons.arrow_back, size: 15),
                      label: const Text('Promote to Fitch Step'),
                    ),
                ],
              ],
            ),
          ),
        ),
      ],
    );
  }
}

class _PlotControlBtn extends StatelessWidget {
  const _PlotControlBtn({required this.icon, required this.onTap});

  final IconData icon;
  final VoidCallback onTap;

  @override
  Widget build(BuildContext context) {
    return Material(
      color: const Color(0xCC131822),
      borderRadius: BorderRadius.circular(4),
      child: InkWell(
        onTap: onTap,
        borderRadius: BorderRadius.circular(4),
        child: Padding(
          padding: const EdgeInsets.all(5),
          child: Icon(icon, size: 15, color: const Color(0xFFCBD5E1)),
        ),
      ),
    );
  }
}

class _AlgebraPlotPainter extends CustomPainter {
  _AlgebraPlotPainter({required this.xMin, required this.xMax, required this.series});

  final double xMin;
  final double xMax;
  final List<PlotSeries> series;

  Color _parseColor(String hex) {
    final clean = hex.replaceFirst('#', '');
    final val = int.tryParse(clean, radix: 16);
    if (val == null) return const Color(0xFF38BDF8);
    return Color(0xFF000000 | val);
  }

  @override
  void paint(Canvas canvas, Size size) {
    // Auto-compute clamped y range from sampled curves
    var yMin = double.infinity;
    var yMax = double.negativeInfinity;
    for (final s in series) {
      for (final p in s.points) {
        if (p == null) continue;
        if (p[1].isFinite) {
          yMin = math.min(yMin, p[1]);
          yMax = math.max(yMax, p[1]);
        }
      }
    }
    if (!yMin.isFinite || !yMax.isFinite || (yMax - yMin).abs() < 1e-6) {
      yMin = -5.0;
      yMax = 5.0;
    } else {
      final pad = (yMax - yMin) * 0.15;
      yMin -= pad;
      yMax += pad;
    }

    double mapX(double x) => (x - xMin) / (xMax - xMin) * size.width;
    double mapY(double y) => size.height - ((y - yMin) / (yMax - yMin) * size.height);

    // Subtle coordinate grid
    final gridPaint = Paint()
      ..color = const Color(0xFF1A2230)
      ..strokeWidth = 1;
    for (var i = 1; i < 6; i++) {
      final gx = size.width * i / 6;
      final gy = size.height * i / 6;
      canvas.drawLine(Offset(gx, 0), Offset(gx, size.height), gridPaint);
      canvas.drawLine(Offset(0, gy), Offset(size.width, gy), gridPaint);
    }

    // X and Y axes
    final axisPaint = Paint()
      ..color = const Color(0xFF475569)
      ..strokeWidth = 1.4;
    if (xMin <= 0 && xMax >= 0) {
      final ax = mapX(0);
      canvas.drawLine(Offset(ax, 0), Offset(ax, size.height), axisPaint);
    }
    if (yMin <= 0 && yMax >= 0) {
      final ay = mapY(0);
      canvas.drawLine(Offset(0, ay), Offset(size.width, ay), axisPaint);
    }

    // Curves
    for (final s in series) {
      final curvePaint = Paint()
        ..color = _parseColor(s.colorHex)
        ..strokeWidth = 2.0
        ..style = PaintingStyle.stroke
        ..strokeCap = StrokeCap.round;
      final path = Path();
      var penDown = false;
      for (final pt in s.points) {
        if (pt == null) {
          penDown = false;
          continue;
        }
        final px = mapX(pt[0]);
        final py = mapY(pt[1]);
        if (py < -200 || py > size.height + 200) {
          penDown = false;
          continue;
        }
        if (!penDown) {
          path.moveTo(px, py);
          penDown = true;
        } else {
          path.lineTo(px, py);
        }
      }
      canvas.drawPath(path, curvePaint);
    }
  }

  @override
  bool shouldRepaint(covariant _AlgebraPlotPainter oldDelegate) =>
      oldDelegate.xMin != xMin || oldDelegate.xMax != xMax || oldDelegate.series != series;
}
