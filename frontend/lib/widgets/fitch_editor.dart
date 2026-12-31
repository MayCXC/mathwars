import 'package:flutter/material.dart';

import '../models/models.dart';
import 'math_view.dart';

/// Pure-Flutter recursive Fitch notation proof editor with live `SmartMath` rendering,
/// custom compact math/logic symbol bar, bidirectional Lean 4 toggle, and inline
/// kernel diagnostics (zero third-party keyboard packages).
class FitchWorkbench extends StatefulWidget {
  const FitchWorkbench({
    super.key,
    required this.kata,
    required this.fitchRoot,
    required this.leanBody,
    required this.verification,
    required this.busy,
    required this.aiBusy,
    required this.aiSuggestion,
    required this.onFitchChanged,
    required this.onLeanChanged,
    required this.onSyncToLean,
    required this.onSyncToFitch,
    required this.onCheck,
    required this.onSubmit,
    required this.onCompileStep,
    required this.onApplyAiTactic,
  });

  final KataModel kata;
  final FitchScope fitchRoot;
  final String leanBody;
  final VerificationResultModel? verification;
  final bool busy;
  final bool aiBusy;
  final Map<String, dynamic>? aiSuggestion;
  final VoidCallback onFitchChanged;
  final ValueChanged<String> onLeanChanged;
  final Future<void> Function() onSyncToLean;
  final Future<void> Function() onSyncToFitch;
  final Future<void> Function() onCheck;
  final Future<void> Function() onSubmit;
  final Future<void> Function(String stepIntent, {bool deep}) onCompileStep;
  final ValueChanged<String> onApplyAiTactic;

  @override
  State<FitchWorkbench> createState() => _FitchWorkbenchState();
}

class _FitchWorkbenchState extends State<FitchWorkbench> {
  bool _rawLeanMode = false;
  late TextEditingController _leanCtrl;
  final TextEditingController _aiIntentCtrl = TextEditingController();
  TextEditingController? _activeFieldCtrl;
  int _idCounter = 100;

  static const _symbols = <String>[
    '∀', '∃', '→', '↔', '∧', '∨', '¬', '≤', '≥', '≠', '∣', '⟨', '⟩', 'ℕ', 'ℤ',
  ];

  static const _rules = <String>[
    'Have', 'Calc', '→E', '∧I', '∧E1', '∧E2', '∨I1', '∨I2', '¬E', '⊥E',
    'Omega', 'Simp', 'Exact', 'Rewrite', 'Decide', 'Rfl', 'Tactic',
  ];

  @override
  void initState() {
    super.initState();
    _leanCtrl = TextEditingController(text: widget.leanBody);
  }

  @override
  void didUpdateWidget(covariant FitchWorkbench oldWidget) {
    super.didUpdateWidget(oldWidget);
    if (oldWidget.kata.id != widget.kata.id ||
        (_leanCtrl.text != widget.leanBody && !_rawLeanMode)) {
      _leanCtrl.text = widget.leanBody;
    }
  }

  @override
  void dispose() {
    _leanCtrl.dispose();
    _aiIntentCtrl.dispose();
    super.dispose();
  }

  String _nextId(String prefix) => '$prefix${++_idCounter}';

  void _insertSymbol(String sym) {
    final ctrl = _rawLeanMode ? _leanCtrl : (_activeFieldCtrl ?? _leanCtrl);
    final sel = ctrl.selection;
    final text = ctrl.text;
    final start = sel.isValid ? sel.start : text.length;
    final end = sel.isValid ? sel.end : text.length;
    final next = text.replaceRange(start, end, sym);
    ctrl.value = TextEditingValue(
      text: next,
      selection: TextSelection.collapsed(offset: start + sym.length),
    );
    if (_rawLeanMode) {
      widget.onLeanChanged(next);
    }
  }

  Future<void> _toggleMode(bool rawLean) async {
    if (rawLean == _rawLeanMode) return;
    if (rawLean) {
      await widget.onSyncToLean();
    } else {
      await widget.onSyncToFitch();
    }
    setState(() => _rawLeanMode = rawLean);
  }

  Map<String, KernelDiagnostic> _diagsByFitchId() {
    final map = <String, KernelDiagnostic>{};
    for (final d in widget.verification?.diagnostics ?? const <KernelDiagnostic>[]) {
      if (d.fitchLineId != null && d.fitchLineId!.isNotEmpty) {
        map[d.fitchLineId!] = d;
      }
    }
    return map;
  }

  @override
  Widget build(BuildContext context) {
    final ver = widget.verification;
    final diagMap = _diagsByFitchId();
    var lineCounter = 0;

    Widget buildScope(FitchScope scope, int depth, FitchScope? parent) {
      const barColors = [
        Color(0xFF38BDF8),
        Color(0xFFA78BFA),
        Color(0xFF34D399),
        Color(0xFFFBBF24),
      ];
      final barColor = barColors[depth % barColors.length];

      return Container(
        margin: EdgeInsets.only(left: depth == 0 ? 0 : 18, top: 6, bottom: 6),
        decoration: BoxDecoration(
          border: Border(left: BorderSide(color: barColor, width: 2.5)),
          color: depth == 0 ? Colors.transparent : const Color(0xFF0F141E),
        ),
        padding: const EdgeInsets.only(left: 12, top: 4, bottom: 6, right: 6),
        child: Column(
          crossAxisAlignment: CrossAxisAlignment.stretch,
          children: [
            if (scope.title.isNotEmpty || depth > 0)
              Padding(
                padding: const EdgeInsets.only(bottom: 4),
                child: Row(
                  children: [
                    Text(
                      scope.title.isNotEmpty ? scope.title : 'Subproof (${scope.kind})',
                      style: TextStyle(
                        fontSize: 11,
                        fontWeight: FontWeight.w600,
                        color: barColor,
                        letterSpacing: 0.4,
                      ),
                    ),
                    const Spacer(),
                    if (parent != null)
                      IconButton(
                        tooltip: 'Remove subproof',
                        iconSize: 15,
                        padding: EdgeInsets.zero,
                        constraints: const BoxConstraints(minWidth: 24, minHeight: 24),
                        onPressed: () {
                          parent.items.remove(scope);
                          widget.onFitchChanged();
                        },
                        icon: const Icon(Icons.close, color: Color(0xFF64748B)),
                      ),
                  ],
                ),
              ),
            // Top bar assumptions / premises
            for (final a in scope.assumptions) ...[
              _FitchLineTile(
                key: ValueKey('a_${a.id}'),
                lineNumber: ++lineCounter,
                line: a,
                rules: const ['Premise', 'Assume'],
                diagnostic: diagMap[a.id],
                readOnly: a.kind == 'premise',
                onFocusController: (c) => _activeFieldCtrl = c,
                onChanged: widget.onFitchChanged,
                onDelete: null,
              ),
            ],
            if (scope.assumptions.isNotEmpty)
              Container(
                height: 1.5,
                margin: const EdgeInsets.symmetric(vertical: 4),
                color: barColor.withValues(alpha: 0.65),
              ),
            // Proof body lines and nested subproofs
            for (final item in List<FitchNode>.from(scope.items))
              if (item is FitchScope)
                buildScope(item, depth + 1, scope)
              else if (item is FitchLine)
                _FitchLineTile(
                  key: ValueKey('l_${item.id}'),
                  lineNumber: ++lineCounter,
                  line: item,
                  rules: _rules,
                  diagnostic: diagMap[item.id],
                  readOnly: false,
                  onFocusController: (c) => _activeFieldCtrl = c,
                  onChanged: widget.onFitchChanged,
                  onDelete: () {
                    scope.items.remove(item);
                    widget.onFitchChanged();
                  },
                ),
            // Compact scope controls (OpenLogicProject / Finch idiom)
            Padding(
              padding: const EdgeInsets.only(top: 6),
              child: Wrap(
                spacing: 8,
                children: [
                  _MiniActionButton(
                    icon: Icons.add,
                    label: 'Line',
                    onTap: () {
                      scope.items.add(FitchLine(
                        id: _nextId('l'),
                        label: 'h$_idCounter',
                        formula: '',
                        rule: 'Have',
                        tactic: 'omega',
                        kind: 'step',
                      ));
                      widget.onFitchChanged();
                    },
                  ),
                  _MiniActionButton(
                    icon: Icons.calculate_outlined,
                    label: 'Calc step',
                    onTap: () {
                      scope.items.add(FitchLine(
                        id: _nextId('c'),
                        formula: '_ = ',
                        rule: 'Calc',
                        tactic: 'omega',
                        kind: 'calc',
                      ));
                      widget.onFitchChanged();
                    },
                  ),
                  _MiniActionButton(
                    icon: Icons.subdirectory_arrow_right,
                    label: 'Subproof',
                    onTap: () {
                      scope.items.add(FitchScope(
                        id: _nextId('s'),
                        kind: 'subproof',
                        title: 'Assume h',
                        assumptions: [
                          FitchLine(
                            id: _nextId('a'),
                            label: 'h$_idCounter',
                            formula: '',
                            rule: 'Assume',
                            kind: 'assumption',
                          ),
                        ],
                        items: [
                          FitchLine(
                            id: _nextId('l'),
                            formula: '',
                            rule: 'Exact',
                            kind: 'goal',
                          ),
                        ],
                      ));
                      widget.onFitchChanged();
                    },
                  ),
                ],
              ),
            ),
          ],
        ),
      );
    }

    return Column(
      crossAxisAlignment: CrossAxisAlignment.stretch,
      children: [
        // Kata Theorem Header
        Container(
          padding: const EdgeInsets.all(14),
          decoration: const BoxDecoration(
            color: Color(0xFF131822),
            border: Border(bottom: BorderSide(color: Color(0xFF1F2736))),
          ),
          child: Column(
            crossAxisAlignment: CrossAxisAlignment.start,
            children: [
              Row(
                children: [
                  Text(
                    '${widget.kata.kyu} kyu',
                    style: const TextStyle(
                      fontFamily: 'monospace',
                      fontSize: 12,
                      fontWeight: FontWeight.w700,
                      color: Color(0xFF38BDF8),
                    ),
                  ),
                  const SizedBox(width: 10),
                  Expanded(
                    child: Text(
                      widget.kata.title,
                      style: const TextStyle(fontSize: 17, fontWeight: FontWeight.w700),
                    ),
                  ),
                  SegmentedButton<bool>(
                    segments: const [
                      ButtonSegment(value: false, label: Text('Fitch Boxes')),
                      ButtonSegment(value: true, label: Text('Lean 4')),
                    ],
                    selected: {_rawLeanMode},
                    onSelectionChanged: (s) => _toggleMode(s.first),
                  ),
                ],
              ),
              const SizedBox(height: 6),
              Text(
                widget.kata.prompt,
                style: const TextStyle(fontSize: 13, color: Color(0xFFCBD5E1), height: 1.4),
              ),
              const SizedBox(height: 8),
              Container(
                width: double.infinity,
                padding: const EdgeInsets.symmetric(horizontal: 10, vertical: 8),
                decoration: BoxDecoration(
                  color: const Color(0xFF0B0E14),
                  borderRadius: BorderRadius.circular(6),
                  border: Border.all(color: const Color(0xFF1F2736)),
                ),
                child: Column(
                  crossAxisAlignment: CrossAxisAlignment.start,
                  children: [
                    MathView(
                      leanExprToLatex(widget.kata.theoremSignature),
                      fontSize: 15,
                      color: const Color(0xFFF8FAFC),
                      copyable: true,
                    ),
                    const SizedBox(height: 4),
                    SelectableText(
                      'theorem ${widget.kata.theoremName} ${widget.kata.theoremSignature}',
                      style: const TextStyle(
                        fontFamily: 'monospace',
                        fontSize: 11.5,
                        color: Color(0xFF94A3B8),
                      ),
                    ),
                  ],
                ),
              ),
            ],
          ),
        ),

        // Main Fitch Editor or Raw Lean 4 Editor
        Expanded(
          child: _rawLeanMode
              ? Padding(
                  padding: const EdgeInsets.all(14),
                  child: TextField(
                    controller: _leanCtrl,
                    maxLines: null,
                    expands: true,
                    textAlignVertical: TextAlignVertical.top,
                    style: const TextStyle(
                      fontFamily: 'monospace',
                      fontSize: 13.5,
                      height: 1.5,
                      color: Color(0xFFE2E8F0),
                    ),
                    decoration: InputDecoration(
                      filled: true,
                      fillColor: const Color(0xFF0B0E14),
                      border: OutlineInputBorder(
                        borderRadius: BorderRadius.circular(6),
                        borderSide: const BorderSide(color: Color(0xFF1F2736)),
                      ),
                      hintText: 'Write Lean 4 tactics (0 sorry)...',
                    ),
                    onChanged: widget.onLeanChanged,
                  ),
                )
              : SingleChildScrollView(
                  padding: const EdgeInsets.all(14),
                  child: buildScope(widget.fitchRoot, 0, null),
                ),
        ),

        // Custom Compact Math & Logic Symbol Bar (pure Flutter, inserts at cursor)
        Container(
          padding: const EdgeInsets.symmetric(horizontal: 12, vertical: 6),
          decoration: const BoxDecoration(
            color: Color(0xFF0F141E),
            border: Border(top: BorderSide(color: Color(0xFF1F2736))),
          ),
          child: SingleChildScrollView(
            scrollDirection: Axis.horizontal,
            child: Row(
              children: [
                for (final sym in _symbols)
                  Padding(
                    padding: const EdgeInsets.only(right: 5),
                    child: InkWell(
                      onTap: () => _insertSymbol(sym),
                      borderRadius: BorderRadius.circular(4),
                      child: Container(
                        padding: const EdgeInsets.symmetric(horizontal: 8, vertical: 4),
                        decoration: BoxDecoration(
                          color: const Color(0xFF172030),
                          borderRadius: BorderRadius.circular(4),
                          border: Border.all(color: const Color(0xFF283449)),
                        ),
                        child: Text(
                          sym,
                          style: const TextStyle(fontSize: 14, color: Color(0xFFE2E8F0)),
                        ),
                      ),
                    ),
                  ),
              ],
            ),
          ),
        ),

        // Gemini Step Compiler (Interactions API -> Kernel Probe)
        Container(
          padding: const EdgeInsets.symmetric(horizontal: 12, vertical: 8),
          decoration: const BoxDecoration(
            color: Color(0xFF131822),
            border: Border(top: BorderSide(color: Color(0xFF1F2736))),
          ),
          child: Column(
            crossAxisAlignment: CrossAxisAlignment.stretch,
            children: [
              Row(
                children: [
                  Expanded(
                    child: TextField(
                      controller: _aiIntentCtrl,
                      style: const TextStyle(fontSize: 12.5),
                      decoration: const InputDecoration(
                        isDense: true,
                        hintText: 'Describe a Fitch / algebra step for Gemini to compile into Lean 4...',
                        border: OutlineInputBorder(),
                        contentPadding: EdgeInsets.symmetric(horizontal: 10, vertical: 8),
                      ),
                      onSubmitted: (v) {
                        if (v.trim().isNotEmpty && !widget.aiBusy) {
                          widget.onCompileStep(v.trim());
                        }
                      },
                    ),
                  ),
                  const SizedBox(width: 8),
                  FilledButton.tonal(
                    onPressed: widget.aiBusy
                        ? null
                        : () {
                            final req = _aiIntentCtrl.text.trim().isNotEmpty
                                ? _aiIntentCtrl.text.trim()
                                : 'Fix the latest Lean 4 kernel error and advance the proof.';
                            widget.onCompileStep(req);
                          },
                    child: Text(widget.aiBusy ? 'Compiling...' : 'Compile Step'),
                  ),
                ],
              ),
              if (widget.aiSuggestion != null) ...[
                const SizedBox(height: 8),
                Container(
                  padding: const EdgeInsets.all(10),
                  decoration: BoxDecoration(
                    color: const Color(0xFF0B0E14),
                    borderRadius: BorderRadius.circular(6),
                    border: Border.all(color: const Color(0xFF38BDF8).withValues(alpha: 0.4)),
                  ),
                  child: Row(
                    children: [
                      Expanded(
                        child: Column(
                          crossAxisAlignment: CrossAxisAlignment.start,
                          children: [
                            Text(
                              widget.aiSuggestion!['lean_tactic']?.toString() ?? '',
                              style: const TextStyle(
                                fontFamily: 'monospace',
                                fontSize: 12,
                                color: Color(0xFF38BDF8),
                              ),
                            ),
                            const SizedBox(height: 3),
                            Text(
                              widget.aiSuggestion!['explanation']?.toString() ?? '',
                              style: const TextStyle(fontSize: 12, color: Color(0xFFCBD5E1)),
                            ),
                          ],
                        ),
                      ),
                      const SizedBox(width: 8),
                      FilledButton(
                        onPressed: () {
                          final tac = widget.aiSuggestion!['lean_tactic']?.toString() ?? '';
                          if (tac.isNotEmpty) widget.onApplyAiTactic(tac);
                        },
                        child: const Text('Insert'),
                      ),
                    ],
                  ),
                ),
              ],
            ],
          ),
        ),

        // Kernel Verification Status & Action Strip
        Container(
          padding: const EdgeInsets.symmetric(horizontal: 14, vertical: 10),
          decoration: const BoxDecoration(
            color: Color(0xFF0B0E14),
            border: Border(top: BorderSide(color: Color(0xFF1F2736))),
          ),
          child: Row(
            children: [
              if (ver != null)
                Expanded(
                  child: Row(
                    children: [
                      Icon(
                        ver.verified ? Icons.verified : Icons.error_outline,
                        size: 18,
                        color: ver.verified ? const Color(0xFF34D399) : const Color(0xFFF87171),
                      ),
                      const SizedBox(width: 8),
                      Expanded(
                        child: Text(
                          ver.verified
                              ? 'Lean 4 Verified (${ver.elapsedMs}ms) · ${ver.constructive ? "Constructive" : "Classical"} · axioms: ${ver.axioms.isEmpty ? "none" : ver.axioms.join(", ")}'
                              : (ver.errorReason.isNotEmpty ? ver.errorReason : 'Verification failed'),
                          maxLines: 2,
                          overflow: TextOverflow.ellipsis,
                          style: TextStyle(
                            fontSize: 12,
                            color: ver.verified ? const Color(0xFF34D399) : const Color(0xFFF87171),
                          ),
                        ),
                      ),
                    ],
                  ),
                )
              else
                const Expanded(
                  child: Text(
                    'Kernel idle · Verify against Lean 4 v4.37',
                    style: TextStyle(fontSize: 12, color: Color(0xFF64748B)),
                  ),
                ),
              OutlinedButton(
                onPressed: widget.busy ? null : widget.onCheck,
                child: const Text('Check'),
              ),
              const SizedBox(width: 8),
              FilledButton(
                onPressed: widget.busy ? null : widget.onSubmit,
                style: FilledButton.styleFrom(backgroundColor: const Color(0xFF059669)),
                child: Text(widget.busy ? 'Verifying...' : 'Verify & Submit'),
              ),
            ],
          ),
        ),
      ],
    );
  }
}

class _FitchLineTile extends StatefulWidget {
  const _FitchLineTile({
    super.key,
    required this.lineNumber,
    required this.line,
    required this.rules,
    required this.diagnostic,
    required this.readOnly,
    required this.onFocusController,
    required this.onChanged,
    required this.onDelete,
  });

  final int lineNumber;
  final FitchLine line;
  final List<String> rules;
  final KernelDiagnostic? diagnostic;
  final bool readOnly;
  final ValueChanged<TextEditingController> onFocusController;
  final VoidCallback onChanged;
  final VoidCallback? onDelete;

  @override
  State<_FitchLineTile> createState() => _FitchLineTileState();
}

class _FitchLineTileState extends State<_FitchLineTile> {
  late TextEditingController _formulaCtrl;
  late TextEditingController _tacticCtrl;
  final FocusNode _focusNode = FocusNode();

  @override
  void initState() {
    super.initState();
    _formulaCtrl = TextEditingController(text: widget.line.formula);
    _tacticCtrl = TextEditingController(text: widget.line.tactic);
    _focusNode.addListener(() {
      if (_focusNode.hasFocus) {
        widget.onFocusController(_formulaCtrl);
      }
    });
  }

  @override
  void dispose() {
    _formulaCtrl.dispose();
    _tacticCtrl.dispose();
    _focusNode.dispose();
    super.dispose();
  }

  @override
  Widget build(BuildContext context) {
    final hasErr = widget.diagnostic != null && widget.diagnostic!.severity == 'error';
    final ruleVal = widget.rules.contains(widget.line.rule) ? widget.line.rule : widget.rules.last;

    return Container(
      margin: const EdgeInsets.symmetric(vertical: 3),
      padding: const EdgeInsets.symmetric(horizontal: 8, vertical: 6),
      decoration: BoxDecoration(
        color: hasErr ? const Color(0xFF2B1218) : const Color(0xFF131822),
        borderRadius: BorderRadius.circular(5),
        border: Border.all(
          color: hasErr ? const Color(0xFFF87171) : const Color(0xFF1F2736),
        ),
      ),
      child: Column(
        crossAxisAlignment: CrossAxisAlignment.start,
        children: [
          Row(
            crossAxisAlignment: CrossAxisAlignment.center,
            children: [
              SizedBox(
                width: 24,
                child: Text(
                  '${widget.lineNumber}.',
                  style: const TextStyle(
                    fontFamily: 'monospace',
                    fontSize: 11.5,
                    color: Color(0xFF64748B),
                  ),
                ),
              ),
              if (widget.line.label.isNotEmpty)
                Padding(
                  padding: const EdgeInsets.only(right: 6),
                  child: Text(
                    '${widget.line.label}:',
                    style: const TextStyle(
                      fontFamily: 'monospace',
                      fontSize: 12,
                      color: Color(0xFF38BDF8),
                    ),
                  ),
                ),
              Expanded(
                flex: 3,
                child: widget.readOnly
                    ? MathView(
                        widget.line.displayLatex,
                        fontSize: 14,
                        color: const Color(0xFFF8FAFC),
                      )
                    : Column(
                        crossAxisAlignment: CrossAxisAlignment.start,
                        children: [
                          if (widget.line.formula.trim().isNotEmpty)
                            Padding(
                              padding: const EdgeInsets.only(bottom: 3),
                              child: MathView(
                                leanExprToLatex(widget.line.formula),
                                fontSize: 13.5,
                                color: const Color(0xFFF1F5F9),
                              ),
                            ),
                          TextField(
                            controller: _formulaCtrl,
                            focusNode: _focusNode,
                            style: const TextStyle(fontFamily: 'monospace', fontSize: 12),
                            decoration: const InputDecoration(
                              isDense: true,
                              hintText: 'Formula (e.g. a * a - b * b = (a - b) * (a + b))',
                              border: InputBorder.none,
                              contentPadding: EdgeInsets.symmetric(vertical: 2),
                            ),
                            onChanged: (v) {
                              widget.line.formula = v;
                              widget.line.latex = '';
                              setState(() {});
                              widget.onChanged();
                            },
                          ),
                        ],
                      ),
              ),
              const SizedBox(width: 8),
              // Right-hand Fitch Justification Column
              if (widget.readOnly)
                Text(
                  widget.line.rule,
                  style: const TextStyle(
                    fontFamily: 'monospace',
                    fontSize: 11.5,
                    color: Color(0xFF94A3B8),
                  ),
                )
              else ...[
                DropdownButton<String>(
                  value: ruleVal,
                  isDense: true,
                  underline: const SizedBox.shrink(),
                  style: const TextStyle(
                    fontFamily: 'monospace',
                    fontSize: 11.5,
                    color: Color(0xFFFBBF24),
                  ),
                  dropdownColor: const Color(0xFF131822),
                  items: widget.rules
                      .map((r) => DropdownMenuItem(value: r, child: Text(r)))
                      .toList(),
                  onChanged: (v) {
                    if (v != null) {
                      setState(() => widget.line.rule = v);
                      widget.onChanged();
                    }
                  },
                ),
                const SizedBox(width: 6),
                SizedBox(
                  width: 115,
                  child: TextField(
                    controller: _tacticCtrl,
                    style: const TextStyle(
                      fontFamily: 'monospace',
                      fontSize: 11.5,
                      color: Color(0xFF94A3B8),
                    ),
                    decoration: const InputDecoration(
                      isDense: true,
                      hintText: 'tactic / refs',
                      border: InputBorder.none,
                      contentPadding: EdgeInsets.symmetric(vertical: 2),
                    ),
                    onChanged: (v) {
                      widget.line.tactic = v;
                      widget.onChanged();
                    },
                  ),
                ),
                if (widget.onDelete != null)
                  IconButton(
                    tooltip: 'Delete line',
                    iconSize: 15,
                    padding: EdgeInsets.zero,
                    constraints: const BoxConstraints(minWidth: 22, minHeight: 22),
                    onPressed: widget.onDelete,
                    icon: const Icon(Icons.close, color: Color(0xFF64748B)),
                  ),
              ],
            ],
          ),
          if (widget.diagnostic != null)
            Padding(
              padding: const EdgeInsets.only(left: 24, top: 4),
              child: Text(
                widget.diagnostic!.message,
                style: const TextStyle(
                  fontFamily: 'monospace',
                  fontSize: 11,
                  color: Color(0xFFFCA5A5),
                ),
              ),
            ),
        ],
      ),
    );
  }
}

class _MiniActionButton extends StatelessWidget {
  const _MiniActionButton({required this.icon, required this.label, required this.onTap});

  final IconData icon;
  final String label;
  final VoidCallback onTap;

  @override
  Widget build(BuildContext context) {
    return InkWell(
      onTap: onTap,
      borderRadius: BorderRadius.circular(4),
      child: Padding(
        padding: const EdgeInsets.symmetric(horizontal: 6, vertical: 3),
        child: Row(
          mainAxisSize: MainAxisSize.min,
          children: [
            Icon(icon, size: 13, color: const Color(0xFF94A3B8)),
            const SizedBox(width: 4),
            Text(label, style: const TextStyle(fontSize: 11.5, color: Color(0xFF94A3B8))),
          ],
        ),
      ),
    );
  }
}
