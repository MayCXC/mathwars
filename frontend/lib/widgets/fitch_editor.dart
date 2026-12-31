import 'package:flutter/material.dart';

import '../models/models.dart';
import 'math_view.dart';

/// Homoiconic Fitch-Spreadsheet + Belnap A4 4VL + Reflective Tower (`@ops`) Workbench.
///
/// Renders the backend's flat `Sheet` (`MathJSON` cells + Fitch 1952 subordinate bars `|`)
/// directly via Option A `MathJsonView` widgets, with sub-expression click selection,
/// Belnap A4 badges (`T`/`F`/`B`/`N`), Lichess-style Proof-DAG variation pills, online
/// PUCT MCTS search, and structured `lean-beam` `ProofState` open goals.
class FitchWorkbench extends StatefulWidget {
  const FitchWorkbench({
    super.key,
    required this.sequent,
    required this.activeNode,
    required this.dagNodes,
    required this.busy,
    required this.mctsBusy,
    required this.aiBusy,
    required this.aiSuggestion,
    required this.onDispatchOp,
    required this.onSelectDagNode,
    required this.onRunMcts,
    required this.onCheck,
    required this.onSubmit,
    required this.onCompileStep,
    required this.onInspectSubexprInRepl,
  });

  final SequentModel sequent;
  final ProofNodeModel activeNode;
  final List<ProofNodeModel> dagNodes;
  final bool busy;
  final bool mctsBusy;
  final bool aiBusy;
  final Map<String, dynamic>? aiSuggestion;
  final Future<void> Function(dynamic op, {bool verifyKernel}) onDispatchOp;
  final ValueChanged<ProofNodeModel> onSelectDagNode;
  final VoidCallback onRunMcts;
  final VoidCallback onCheck;
  final VoidCallback onSubmit;
  final Future<void> Function(String stepIntent) onCompileStep;
  final ValueChanged<String> onInspectSubexprInRepl;

  @override
  State<FitchWorkbench> createState() => _FitchWorkbenchState();
}

class _FitchWorkbenchState extends State<FitchWorkbench> {
  int _editorMode = 0; // 0 = Fitch Sheet, 1 = Homoiconic Text, 2 = Lean 4
  late TextEditingController _leanCtrl;
  late TextEditingController _homoiconicCtrl;
  final TextEditingController _replOpCtrl = TextEditingController();
  TextEditingController? _activeFieldCtrl;
  String? _selectedSubexprCellId;
  List<int>? _selectedSubexprPath;
  dynamic _selectedSubexprNode;

  static const _symbols = <String>[
    '∀', '∃', '→', '↔', '∧', '∨', '¬', '≤', '≥', '≠', '∣', '⟨', '⟩', 'ℕ', 'ℤ',
  ];

  static const _rules = <String>[
    'Have', 'Reit', 'Calc', 'Hypothesis', 'Let', '→E', '∧I', '∧E1', '∧E2',
    '∨I1', '∨I2', '¬E', '⊥E', 'Omega', 'Grind', 'Simp', 'Exact', 'Rewrite', 'Decide', 'Rfl', 'Tactic',
  ];

  @override
  void initState() {
    super.initState();
    _leanCtrl = TextEditingController(text: widget.activeNode.leanBody);
    _homoiconicCtrl = TextEditingController(text: widget.activeNode.sheet.homoiconicFitch);
  }

  @override
  void didUpdateWidget(covariant FitchWorkbench oldWidget) {
    super.didUpdateWidget(oldWidget);
    if (oldWidget.activeNode.stateId != widget.activeNode.stateId ||
        oldWidget.sequent.id != widget.sequent.id) {
      if (_editorMode != 2) {
        _leanCtrl.text = widget.activeNode.leanBody;
      }
      if (_editorMode != 1) {
        _homoiconicCtrl.text = widget.activeNode.sheet.homoiconicFitch;
      }
      _selectedSubexprCellId = null;
      _selectedSubexprPath = null;
      _selectedSubexprNode = null;
    }
  }

  @override
  void dispose() {
    _leanCtrl.dispose();
    _homoiconicCtrl.dispose();
    _replOpCtrl.dispose();
    super.dispose();
  }

  void _insertSymbol(String sym) {
    final ctrl = _editorMode == 2
        ? _leanCtrl
        : (_editorMode == 1 ? _homoiconicCtrl : (_activeFieldCtrl ?? _replOpCtrl));
    final sel = ctrl.selection;
    final text = ctrl.text;
    final start = sel.isValid ? sel.start : text.length;
    final end = sel.isValid ? sel.end : text.length;
    final next = text.replaceRange(start, end, sym);
    ctrl.value = TextEditingValue(
      text: next,
      selection: TextSelection.collapsed(offset: start + sym.length),
    );
  }

  Future<void> _switchMode(int nextMode) async {
    if (nextMode == _editorMode) return;
    if (_editorMode == 2 && _leanCtrl.text != widget.activeNode.leanBody) {
      await widget.onDispatchOp(['@lean', _leanCtrl.text]);
    } else if (_editorMode == 1 &&
        _homoiconicCtrl.text != widget.activeNode.sheet.homoiconicFitch) {
      await widget.onDispatchOp(['@fitch', _homoiconicCtrl.text]);
    }
    setState(() {
      _editorMode = nextMode;
      _leanCtrl.text = widget.activeNode.leanBody;
      _homoiconicCtrl.text = widget.activeNode.sheet.homoiconicFitch;
    });
  }

  Future<void> _submitCommandBar() async {
    final text = _replOpCtrl.text.trim();
    if (text.isEmpty) {
      await widget.onCompileStep('Advance or resolve the remaining open goal.');
      return;
    }
    // Homoiconic Level-2 `@op` S-expression or JSON array dispatches straight to the reducer!
    if (text.startsWith('(@') || text.startsWith('@') || text.startsWith('["@')) {
      _replOpCtrl.clear();
      await widget.onDispatchOp(text, verifyKernel: false);
      return;
    }
    await widget.onCompileStep(text);
  }

  Map<String, KernelDiagnostic> _diagsByCellId() {
    final map = <String, KernelDiagnostic>{};
    for (final d in widget.activeNode.verification?.diagnostics ?? const <KernelDiagnostic>[]) {
      if (d.fitchLineId != null && d.fitchLineId!.isNotEmpty) {
        map[d.fitchLineId!] = d;
      }
    }
    return map;
  }

  @override
  Widget build(BuildContext context) {
    final node = widget.activeNode;
    final sheet = node.sheet;
    final ver = node.verification;
    final diagMap = _diagsByCellId();
    final nodeById = {for (final n in widget.dagNodes) n.stateId: n};
    final parentNode = node.parentId != null ? nodeById[node.parentId!] : null;
    final childNodes = node.childrenIds.map((id) => nodeById[id]).whereType<ProofNodeModel>().toList();

    return Column(
      crossAxisAlignment: CrossAxisAlignment.stretch,
      children: [
        // Sequent Header + Mode Switcher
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
                  Container(
                    padding: const EdgeInsets.symmetric(horizontal: 7, vertical: 2),
                    decoration: BoxDecoration(
                      color: const Color(0xFF172030),
                      borderRadius: BorderRadius.circular(4),
                      border: Border.all(color: const Color(0xFF283449)),
                    ),
                    child: Text(
                      'Tier ${widget.sequent.tier} · ${sheet.kind.toUpperCase()}',
                      style: const TextStyle(
                        fontFamily: 'JetBrains Mono',
                        fontSize: 10.5,
                        fontWeight: FontWeight.w700,
                        color: Color(0xFF38BDF8),
                      ),
                    ),
                  ),
                  const SizedBox(width: 10),
                  Expanded(
                    child: Text(
                      widget.sequent.title,
                      maxLines: 1,
                      overflow: TextOverflow.ellipsis,
                      style: const TextStyle(fontSize: 15.5, fontWeight: FontWeight.w700),
                    ),
                  ),
                  SegmentedButton<int>(
                    segments: const [
                      ButtonSegment(value: 0, label: Text('Fitch Sheet')),
                      ButtonSegment(value: 1, label: Text('Homoiconic')),
                      ButtonSegment(value: 2, label: Text('Lean 4')),
                    ],
                    selected: {_editorMode},
                    onSelectionChanged: (s) => _switchMode(s.first),
                  ),
                ],
              ),
              const SizedBox(height: 6),
              Text(
                widget.sequent.prompt,
                style: const TextStyle(fontSize: 12.5, color: Color(0xFFCBD5E1), height: 1.38),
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
                    MathJsonView(
                      widget.sequent.signatureMathJson,
                      fontSize: 15,
                      color: const Color(0xFFF8FAFC),
                      copyText: widget.sequent.theoremSignature,
                    ),
                    const SizedBox(height: 4),
                    SelectableText(
                      'theorem ${widget.sequent.theoremName} ${widget.sequent.theoremSignature}',
                      style: const TextStyle(
                        fontFamily: 'JetBrains Mono',
                        fontFamilyFallback: ['Noto Sans Math'],
                        fontSize: 11,
                        color: Color(0xFF64748B),
                      ),
                    ),
                  ],
                ),
              ),
            ],
          ),
        ),

        // Content-Addressed Proof-DAG Semilattice CRDT Strip + Online PUCT MCTS
        Container(
          padding: const EdgeInsets.symmetric(horizontal: 12, vertical: 6),
          decoration: const BoxDecoration(
            color: Color(0xFF0F141E),
            border: Border(bottom: BorderSide(color: Color(0xFF1F2736))),
          ),
          child: SingleChildScrollView(
            scrollDirection: Axis.horizontal,
            child: Row(
              children: [
                const Icon(Icons.account_tree_outlined, size: 14, color: Color(0xFF38BDF8)),
                const SizedBox(width: 6),
                Text(
                  'DAG ${node.stateId.substring(0, node.stateId.length.clamp(0, 8))} · '
                  'N=${node.visits} · Q=${node.qValue.toStringAsFixed(2)} · '
                  '${widget.dagNodes.length} state${widget.dagNodes.length == 1 ? "" : "s"}',
                  style: const TextStyle(
                    fontFamily: 'JetBrains Mono',
                    fontSize: 11,
                    color: Color(0xFF94A3B8),
                  ),
                ),
                if (parentNode != null) ...[
                  const SizedBox(width: 8),
                  ActionChip(
                    visualDensity: VisualDensity.compact,
                    label: const Text('↑ Parent', style: TextStyle(fontSize: 11)),
                    onPressed: () => widget.onSelectDagNode(parentNode),
                  ),
                ],
                for (var i = 0; i < childNodes.length; i++) ...[
                  const SizedBox(width: 6),
                  ActionChip(
                    visualDensity: VisualDensity.compact,
                    label: Text(
                      'Branch ${i + 1}/${childNodes.length} (Q=${childNodes[i].qValue.toStringAsFixed(2)})',
                      style: const TextStyle(fontSize: 11),
                    ),
                    onPressed: () => widget.onSelectDagNode(childNodes[i]),
                  ),
                ],
                const SizedBox(width: 10),
                OutlinedButton.icon(
                  onPressed: widget.mctsBusy ? null : widget.onRunMcts,
                  icon: const Icon(Icons.travel_explore, size: 14),
                  label: Text(
                    widget.mctsBusy ? 'MCTS...' : 'Explore MCTS',
                    style: const TextStyle(fontSize: 11.5),
                  ),
                ),
              ],
            ),
          ),
        ),

        // Selected Semantic Sub-Expression Inspector Bar (Option A payoff!)
        if (_selectedSubexprNode != null)
          Container(
            padding: const EdgeInsets.symmetric(horizontal: 12, vertical: 6),
            color: const Color(0xFF162235),
            child: Row(
              children: [
                const Text(
                  'Sub-term:',
                  style: TextStyle(fontSize: 11.5, fontWeight: FontWeight.w600, color: Color(0xFF38BDF8)),
                ),
                const SizedBox(width: 8),
                Expanded(
                  child: MathJsonView(_selectedSubexprNode, fontSize: 13.5),
                ),
                TextButton.icon(
                  onPressed: () => widget.onInspectSubexprInRepl(mathJsonToPlainText(_selectedSubexprNode)),
                  icon: const Icon(Icons.show_chart, size: 14),
                  label: const Text('Plot in Explanaria', style: TextStyle(fontSize: 11.5)),
                ),
                IconButton(
                  iconSize: 14,
                  onPressed: () => setState(() {
                    _selectedSubexprCellId = null;
                    _selectedSubexprPath = null;
                    _selectedSubexprNode = null;
                  }),
                  icon: const Icon(Icons.close, color: Color(0xFF94A3B8)),
                ),
              ],
            ),
          ),

        // Reflection Log Banner (e.g. why `@invert` refused on Overdetermined `B` vs flipped `F`)
        if (sheet.reflectionLog.isNotEmpty)
          Container(
            padding: const EdgeInsets.symmetric(horizontal: 12, vertical: 7),
            color: const Color(0xFF291D0E),
            child: Text(
              sheet.reflectionLog,
              style: const TextStyle(fontSize: 11.5, color: Color(0xFFFCD34D)),
            ),
          ),

        // Main Editor Body
        Expanded(
          child: _editorMode == 2
              ? _buildRawEditor(
                  controller: _leanCtrl,
                  hint: 'Write Lean 4 tactics (0 sorry)...',
                  onSyncNow: () => widget.onDispatchOp(['@lean', _leanCtrl.text]),
                )
              : _editorMode == 1
                  ? _buildRawEditor(
                      controller: _homoiconicCtrl,
                      hint: '1 | | h1 : 2*a*b <= a*a + b*b  [Have]',
                      onSyncNow: () => widget.onDispatchOp(['@fitch', _homoiconicCtrl.text]),
                    )
                  : _buildFitchSheetList(sheet, diagMap),
        ),

        // Structured `lean-beam` (`Beam/LSP/Lib/Goal.lean`) Open Goals Strip
        if (ver != null && ver.goals.isNotEmpty)
          Container(
            constraints: const BoxConstraints(maxHeight: 110),
            padding: const EdgeInsets.symmetric(horizontal: 12, vertical: 8),
            decoration: const BoxDecoration(
              color: Color(0xFF0E1522),
              border: Border(top: BorderSide(color: Color(0xFF1F2736))),
            ),
            child: SingleChildScrollView(
              child: Column(
                crossAxisAlignment: CrossAxisAlignment.start,
                children: [
                  Text(
                    'OPEN GOALS (${ver.goals.length})',
                    style: const TextStyle(
                      fontFamily: 'JetBrains Mono',
                      fontSize: 10.5,
                      fontWeight: FontWeight.w700,
                      color: Color(0xFF38BDF8),
                    ),
                  ),
                  const SizedBox(height: 4),
                  for (final g in ver.goals)
                    Padding(
                      padding: const EdgeInsets.only(bottom: 4),
                      child: Row(
                        children: [
                          if (g.userName != null && g.userName!.isNotEmpty)
                            Padding(
                              padding: const EdgeInsets.only(right: 6),
                              child: Text(
                                'case ${g.userName}:',
                                style: const TextStyle(
                                  fontFamily: 'JetBrains Mono',
                                  fontSize: 11,
                                  color: Color(0xFFA78BFA),
                                ),
                              ),
                            ),
                          Text(
                            g.goalPrefix,
                            style: const TextStyle(fontSize: 13.5, color: Color(0xFFFBBF24)),
                          ),
                          Expanded(
                            child: MathJsonView(g.targetMathJson, fontSize: 13.5),
                          ),
                        ],
                      ),
                    ),
                ],
              ),
            ),
          ),

        // Compact Math & Logic Symbol Bar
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
                          style: const TextStyle(
                            fontFamily: 'Noto Sans Math',
                            fontSize: 14,
                            color: Color(0xFFE2E8F0),
                          ),
                        ),
                      ),
                    ),
                  ),
              ],
            ),
          ),
        ),

        // Reflective Level-2 `@op` REPL + Gemini Interactions Step Compiler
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
                      controller: _replOpCtrl,
                      style: const TextStyle(fontFamily: 'JetBrains Mono', fontSize: 12),
                      decoration: const InputDecoration(
                        isDense: true,
                        hintText: 'Level-2 op e.g. (@invert c1) / (@domain a -5 5) OR natural-math step for Gemini...',
                        border: OutlineInputBorder(),
                        contentPadding: EdgeInsets.symmetric(horizontal: 10, vertical: 8),
                      ),
                      onSubmitted: (_) => _submitCommandBar(),
                    ),
                  ),
                  const SizedBox(width: 8),
                  FilledButton.tonal(
                    onPressed: widget.aiBusy ? null : _submitCommandBar,
                    child: Text(widget.aiBusy ? 'Running...' : 'Eval / Compile'),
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
                                fontFamily: 'JetBrains Mono',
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
                      if ((widget.aiSuggestion!['lean_tactic']?.toString() ?? '').isNotEmpty)
                        FilledButton(
                          onPressed: () {
                            final tac = widget.aiSuggestion!['lean_tactic'].toString();
                            final nextLean = node.leanBody.trim().isEmpty
                                ? '  $tac'
                                : '${node.leanBody.trimRight()}\n  $tac';
                            widget.onDispatchOp(['@lean', nextLean], verifyKernel: true);
                          },
                          child: const Text('Apply'),
                        ),
                    ],
                  ),
                ),
              ],
            ],
          ),
        ),

        // Belnap 4VL Summary + Zero-Trust Lean 4 Kernel Bar
        Container(
          padding: const EdgeInsets.symmetric(horizontal: 14, vertical: 10),
          decoration: const BoxDecoration(
            color: Color(0xFF0B0E14),
            border: Border(top: BorderSide(color: Color(0xFF1F2736))),
          ),
          child: Row(
            children: [
              Expanded(
                child: ver != null
                    ? Row(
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
                                  ? 'Proved (T) in Lean 4 (${ver.elapsedMs}ms) · ${ver.constructive ? "Constructive" : "Classical"} · axioms: ${ver.axioms.isEmpty ? "none" : ver.axioms.join(", ")}'
                                  : (ver.errorReason.isNotEmpty ? ver.errorReason : 'Kernel check failed'),
                              maxLines: 2,
                              overflow: TextOverflow.ellipsis,
                              style: TextStyle(
                                fontSize: 12,
                                color: ver.verified ? const Color(0xFF34D399) : const Color(0xFFF87171),
                              ),
                            ),
                          ),
                        ],
                      )
                    : Text(
                        'Belnap A4: T=${sheet.val4Summary["T"] ?? 0} · '
                        'F=${sheet.val4Summary["F"] ?? 0} · '
                        'B=${sheet.val4Summary["B"] ?? 0} · '
                        'N=${sheet.val4Summary["N"] ?? 0}',
                        style: const TextStyle(
                          fontFamily: 'JetBrains Mono',
                          fontSize: 11.5,
                          color: Color(0xFF94A3B8),
                        ),
                      ),
              ),
              OutlinedButton(
                onPressed: widget.busy ? null : widget.onCheck,
                child: const Text('Check Kernel'),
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

  Widget _buildRawEditor({
    required TextEditingController controller,
    required String hint,
    required VoidCallback onSyncNow,
  }) {
    return Padding(
      padding: const EdgeInsets.all(14),
      child: Column(
        crossAxisAlignment: CrossAxisAlignment.stretch,
        children: [
          Expanded(
            child: TextField(
              controller: controller,
              maxLines: null,
              expands: true,
              textAlignVertical: TextAlignVertical.top,
              style: const TextStyle(
                fontFamily: 'JetBrains Mono',
                fontFamilyFallback: ['Noto Sans Math'],
                fontSize: 13,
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
                hintText: hint,
              ),
            ),
          ),
          const SizedBox(height: 8),
          Align(
            alignment: Alignment.centerRight,
            child: OutlinedButton.icon(
              onPressed: onSyncNow,
              icon: const Icon(Icons.sync, size: 15),
              label: const Text('Sync into Proof-DAG'),
            ),
          ),
        ],
      ),
    );
  }

  Widget _buildFitchSheetList(SheetModel sheet, Map<String, KernelDiagnostic> diagMap) {
    return ListView(
      padding: const EdgeInsets.all(14),
      children: [
        for (var idx = 0; idx < sheet.cells.length; idx++) ...[
          _FitchSheetRowTile(
            key: ValueKey('${widget.activeNode.stateId}_${sheet.cells[idx].id}'),
            rowNumber: idx + 1,
            cell: sheet.cells[idx],
            isLastHypothesisOfScope: sheet.cells[idx].role == 'hypothesis' &&
                (idx + 1 == sheet.cells.length ||
                    sheet.cells[idx + 1].role != 'hypothesis' ||
                    sheet.cells[idx + 1].depth != sheet.cells[idx].depth),
            rules: _rules,
            diagnostic: diagMap[sheet.cells[idx].id],
            selectedSubexprPath:
                _selectedSubexprCellId == sheet.cells[idx].id ? _selectedSubexprPath : null,
            onSelectSubexpr: (sel) {
              setState(() {
                _selectedSubexprCellId = sheet.cells[idx].id;
                _selectedSubexprPath = sel.path;
                _selectedSubexprNode = sel.node;
              });
            },
            onFocusController: (c) => _activeFieldCtrl = c,
            onDispatchOp: (op) => widget.onDispatchOp(op),
          ),
        ],
        const SizedBox(height: 10),
        Wrap(
          spacing: 8,
          runSpacing: 6,
          children: [
            _MiniActionButton(
              icon: Icons.add,
              label: 'Add Claim',
              onTap: () => widget.onDispatchOp([
                '@add',
                {
                  'depth': 0,
                  'role': 'claim',
                  'label': 'h${sheet.cells.length + 1}',
                  'formula': widget.sequent.replExpression.isNotEmpty
                      ? widget.sequent.replExpression
                      : (sheet.goalFormula.isNotEmpty ? sheet.goalFormula : '0 ≤ 0'),
                  'rule': 'Have',
                  'tactic': 'omega',
                }
              ]),
            ),
            _MiniActionButton(
              icon: Icons.functions,
              label: 'Add Let Formula',
              onTap: () => widget.onDispatchOp([
                '@add',
                {
                  'depth': 0,
                  'role': 'let',
                  'label': 'f${sheet.cells.length + 1}',
                  'formula': 'x ^ 2',
                  'rule': 'Let',
                  'tactic': 'rfl',
                  'plotted': true,
                }
              ]),
            ),
            _MiniActionButton(
              icon: Icons.subdirectory_arrow_right,
              label: 'Subordinate Proof',
              onTap: () => widget.onDispatchOp(['@subproof', 'P', 1]),
            ),
          ],
        ),
      ],
    );
  }
}

class _FitchSheetRowTile extends StatefulWidget {
  const _FitchSheetRowTile({
    super.key,
    required this.rowNumber,
    required this.cell,
    required this.isLastHypothesisOfScope,
    required this.rules,
    required this.diagnostic,
    required this.selectedSubexprPath,
    required this.onSelectSubexpr,
    required this.onFocusController,
    required this.onDispatchOp,
  });

  final int rowNumber;
  final SheetCellModel cell;
  final bool isLastHypothesisOfScope;
  final List<String> rules;
  final KernelDiagnostic? diagnostic;
  final List<int>? selectedSubexprPath;
  final ValueChanged<MathSubexprSelection> onSelectSubexpr;
  final ValueChanged<TextEditingController> onFocusController;
  final ValueChanged<dynamic> onDispatchOp;

  @override
  State<_FitchSheetRowTile> createState() => _FitchSheetRowTileState();
}

class _FitchSheetRowTileState extends State<_FitchSheetRowTile> {
  late TextEditingController _formulaCtrl;
  late TextEditingController _tacticCtrl;
  final FocusNode _focusNode = FocusNode();
  bool _editing = false;

  static const _barColors = <Color>[
    Color(0xFF38BDF8),
    Color(0xFFA78BFA),
    Color(0xFF34D399),
    Color(0xFFFBBF24),
  ];

  @override
  void initState() {
    super.initState();
    _formulaCtrl = TextEditingController(text: widget.cell.formula);
    _tacticCtrl = TextEditingController(text: widget.cell.tactic);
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

  ({Color bg, Color fg, String tag}) _val4Style(String val4) {
    switch (val4) {
      case 'T':
        return (bg: const Color(0xFF063729), fg: const Color(0xFF34D399), tag: 'T Proved');
      case 'F':
        return (bg: const Color(0xFF3B1219), fg: const Color(0xFFF87171), tag: 'F Refuted');
      case 'B':
        return (bg: const Color(0xFF36240B), fg: const Color(0xFFFBBF24), tag: 'B Overdet');
      default:
        return (bg: const Color(0xFF172030), fg: const Color(0xFF94A3B8), tag: 'N Underdet');
    }
  }

  String _fmtWitness(Map<String, String>? w) {
    if (w == null || w.isEmpty) return '';
    return w.entries.map((e) => '${e.key}=${e.value}').join(', ');
  }

  @override
  Widget build(BuildContext context) {
    final c = widget.cell;
    final isLockedHeader = c.depth == 0 && (c.role == 'domain' || c.role == 'hypothesis');
    final hasErr = (widget.diagnostic != null && widget.diagnostic!.severity == 'error') ||
        c.scopeError.isNotEmpty;
    final vStyle = _val4Style(c.val4);
    final ruleVal = widget.rules.contains(c.rule) ? c.rule : widget.rules.last;

    return IntrinsicHeight(
      child: Row(
        crossAxisAlignment: CrossAxisAlignment.stretch,
        children: [
          // Row Number
          SizedBox(
            width: 26,
            child: Padding(
              padding: const EdgeInsets.only(top: 10),
              child: Text(
                '${widget.rowNumber}',
                style: const TextStyle(
                  fontFamily: 'JetBrains Mono',
                  fontSize: 11,
                  color: Color(0xFF64748B),
                ),
              ),
            ),
          ),
          // Authentic Fitch 1952 nested vertical subordinate bars (`| |`)
          for (var d = 0; d <= c.depth; d++)
            Container(
              width: 11,
              margin: const EdgeInsets.only(right: 3),
              decoration: BoxDecoration(
                border: Border(
                  left: BorderSide(color: _barColors[d % _barColors.length], width: 2.3),
                ),
              ),
            ),
          // Cell Card
          Expanded(
            child: Column(
              crossAxisAlignment: CrossAxisAlignment.stretch,
              children: [
                Container(
                  margin: const EdgeInsets.symmetric(vertical: 2.5),
                  padding: const EdgeInsets.symmetric(horizontal: 10, vertical: 7),
                  decoration: BoxDecoration(
                    color: hasErr ? const Color(0xFF2B1218) : const Color(0xFF131822),
                    borderRadius: BorderRadius.circular(5),
                    border: Border.all(
                      color: hasErr
                          ? const Color(0xFFF87171)
                          : (c.val4 == 'F'
                              ? const Color(0x99F87171)
                              : (c.val4 == 'B' ? const Color(0x88FBBF24) : const Color(0xFF1F2736))),
                    ),
                  ),
                  child: Column(
                    crossAxisAlignment: CrossAxisAlignment.start,
                    children: [
                      Row(
                        children: [
                          if (c.label.isNotEmpty)
                            Padding(
                              padding: const EdgeInsets.only(right: 6),
                              child: Text(
                                '${c.label}${c.role == "let" ? " ≔" : ":"}',
                                style: const TextStyle(
                                  fontFamily: 'JetBrains Mono',
                                  fontSize: 12,
                                  color: Color(0xFF38BDF8),
                                ),
                              ),
                            ),
                          // Option A: Native Flutter MathJSON Widget Tree!
                          Expanded(
                            child: _editing && !isLockedHeader
                                ? TextField(
                                    controller: _formulaCtrl,
                                    focusNode: _focusNode,
                                    autofocus: true,
                                    style: const TextStyle(fontFamily: 'JetBrains Mono', fontSize: 12.5),
                                    decoration: const InputDecoration(
                                      isDense: true,
                                      border: OutlineInputBorder(),
                                      contentPadding: EdgeInsets.symmetric(horizontal: 8, vertical: 6),
                                    ),
                                    onSubmitted: (v) {
                                      setState(() => _editing = false);
                                      widget.onDispatchOp([
                                        '@edit',
                                        c.id,
                                        {'formula': v, 'tactic': _tacticCtrl.text}
                                      ]);
                                    },
                                  )
                                : MathJsonView(
                                    c.mathJson,
                                    fontSize: 14,
                                    color: const Color(0xFFF8FAFC),
                                    copyText: c.formula,
                                    selectedPath: widget.selectedSubexprPath,
                                    onSelectSubexpr: widget.onSelectSubexpr,
                                  ),
                          ),
                          const SizedBox(width: 8),
                          // Belnap A4 4VL Badge
                          if (c.role != 'domain')
                            Container(
                              padding: const EdgeInsets.symmetric(horizontal: 6, vertical: 2),
                              decoration: BoxDecoration(
                                color: vStyle.bg,
                                borderRadius: BorderRadius.circular(4),
                              ),
                              child: Text(
                                vStyle.tag,
                                style: TextStyle(
                                  fontFamily: 'JetBrains Mono',
                                  fontSize: 10,
                                  fontWeight: FontWeight.w600,
                                  color: vStyle.fg,
                                ),
                              ),
                            ),
                          // Reflective `@invert` button on `F` (Refuted) or `B` (Overdetermined explanation)
                          if (c.val4 == 'F' || c.val4 == 'B') ...[
                            const SizedBox(width: 5),
                            InkWell(
                              onTap: () => widget.onDispatchOp(['@invert', c.id]),
                              borderRadius: BorderRadius.circular(4),
                              child: Container(
                                padding: const EdgeInsets.symmetric(horizontal: 6, vertical: 2),
                                decoration: BoxDecoration(
                                  color: const Color(0xFF1E293B),
                                  borderRadius: BorderRadius.circular(4),
                                  border: Border.all(color: vStyle.fg.withValues(alpha: 0.6)),
                                ),
                                child: Text(
                                  '@invert',
                                  style: TextStyle(
                                    fontFamily: 'JetBrains Mono',
                                    fontSize: 10,
                                    color: vStyle.fg,
                                  ),
                                ),
                              ),
                            ),
                          ],
                          // `@plot` toggle for Explanaria canvas
                          if (c.role != 'domain') ...[
                            const SizedBox(width: 4),
                            IconButton(
                              tooltip: c.plotted ? 'Hide from Explanaria plot' : 'Plot on Explanaria canvas (@plot)',
                              iconSize: 15,
                              padding: EdgeInsets.zero,
                              constraints: const BoxConstraints(minWidth: 24, minHeight: 24),
                              onPressed: () => widget.onDispatchOp(['@plot', c.id, !c.plotted]),
                              icon: Icon(
                                Icons.show_chart,
                                color: c.plotted ? const Color(0xFF38BDF8) : const Color(0xFF475569),
                              ),
                            ),
                          ],
                          const SizedBox(width: 6),
                          // Justification Rule & Controls
                          if (isLockedHeader)
                            Text(
                              c.rule,
                              style: const TextStyle(
                                fontFamily: 'JetBrains Mono',
                                fontSize: 11,
                                color: Color(0xFF94A3B8),
                              ),
                            )
                          else ...[
                            DropdownButton<String>(
                              value: ruleVal,
                              isDense: true,
                              underline: const SizedBox.shrink(),
                              style: const TextStyle(
                                fontFamily: 'JetBrains Mono',
                                fontSize: 11,
                                color: Color(0xFFFBBF24),
                              ),
                              dropdownColor: const Color(0xFF131822),
                              items: widget.rules
                                  .map((r) => DropdownMenuItem(value: r, child: Text(r)))
                                  .toList(),
                              onChanged: (v) {
                                if (v != null) {
                                  widget.onDispatchOp([
                                    '@edit',
                                    c.id,
                                    {'rule': v}
                                  ]);
                                }
                              },
                            ),
                            IconButton(
                              tooltip: _editing ? 'Save row' : 'Edit formula / tactic',
                              iconSize: 14,
                              padding: EdgeInsets.zero,
                              constraints: const BoxConstraints(minWidth: 22, minHeight: 22),
                              onPressed: () {
                                if (_editing) {
                                  setState(() => _editing = false);
                                  widget.onDispatchOp([
                                    '@edit',
                                    c.id,
                                    {'formula': _formulaCtrl.text, 'tactic': _tacticCtrl.text}
                                  ]);
                                } else {
                                  setState(() => _editing = true);
                                }
                              },
                              icon: Icon(
                                _editing ? Icons.check : Icons.edit_outlined,
                                color: const Color(0xFF94A3B8),
                              ),
                            ),
                            IconButton(
                              tooltip: 'Outdent bar (<|)',
                              iconSize: 14,
                              padding: EdgeInsets.zero,
                              constraints: const BoxConstraints(minWidth: 20, minHeight: 22),
                              onPressed: c.depth > 0
                                  ? () => widget.onDispatchOp(['@indent', c.id, -1])
                                  : null,
                              icon: const Icon(Icons.format_indent_decrease, color: Color(0xFF64748B)),
                            ),
                            IconButton(
                              tooltip: 'Indent into subordinate proof (|>)',
                              iconSize: 14,
                              padding: EdgeInsets.zero,
                              constraints: const BoxConstraints(minWidth: 20, minHeight: 22),
                              onPressed: () => widget.onDispatchOp(['@indent', c.id, 1]),
                              icon: const Icon(Icons.format_indent_increase, color: Color(0xFF64748B)),
                            ),
                            IconButton(
                              tooltip: 'Delete row',
                              iconSize: 14,
                              padding: EdgeInsets.zero,
                              constraints: const BoxConstraints(minWidth: 20, minHeight: 22),
                              onPressed: () => widget.onDispatchOp(['@delete', c.id]),
                              icon: const Icon(Icons.close, color: Color(0xFF64748B)),
                            ),
                          ],
                        ],
                      ),
                      if (_editing && !isLockedHeader)
                        Padding(
                          padding: const EdgeInsets.only(top: 6),
                          child: TextField(
                            controller: _tacticCtrl,
                            style: const TextStyle(
                              fontFamily: 'JetBrains Mono',
                              fontSize: 11.5,
                              color: Color(0xFF94A3B8),
                            ),
                            decoration: const InputDecoration(
                              isDense: true,
                              labelText: 'Lean 4 justification tactic',
                              border: OutlineInputBorder(),
                              contentPadding: EdgeInsets.symmetric(horizontal: 8, vertical: 6),
                            ),
                          ),
                        ),
                      // Witness line for Refuted (F) / Overdetermined (B)
                      if (c.val4 == 'F' && c.wNeg != null)
                        Padding(
                          padding: const EdgeInsets.only(top: 4),
                          child: Text(
                            'Countermodel witness w₋: (${_fmtWitness(c.wNeg)})',
                            style: const TextStyle(
                              fontFamily: 'JetBrains Mono',
                              fontSize: 10.5,
                              color: Color(0xFFFCA5A5),
                            ),
                          ),
                        ),
                      if (c.val4 == 'B' && (c.wPos != null || c.wNeg != null))
                        Padding(
                          padding: const EdgeInsets.only(top: 4),
                          child: Text(
                            'Independent of active hypotheses: true at (${_fmtWitness(c.wPos)}), false at (${_fmtWitness(c.wNeg)})',
                            style: const TextStyle(
                              fontFamily: 'JetBrains Mono',
                              fontSize: 10.5,
                              color: Color(0xFFFDE68A),
                            ),
                          ),
                        ),
                      if (c.scopeError.isNotEmpty)
                        Padding(
                          padding: const EdgeInsets.only(top: 4),
                          child: Text(
                            c.scopeError,
                            style: const TextStyle(
                              fontFamily: 'JetBrains Mono',
                              fontSize: 10.5,
                              color: Color(0xFFFCA5A5),
                            ),
                          ),
                        ),
                      if (c.reflectionNote.isNotEmpty)
                        Padding(
                          padding: const EdgeInsets.only(top: 4),
                          child: Text(
                            c.reflectionNote,
                            style: const TextStyle(fontSize: 11, color: Color(0xFF93C5FD)),
                          ),
                        ),
                      if (widget.diagnostic != null)
                        Padding(
                          padding: const EdgeInsets.only(top: 4),
                          child: Text(
                            widget.diagnostic!.message,
                            style: const TextStyle(
                              fontFamily: 'JetBrains Mono',
                              fontSize: 10.5,
                              color: Color(0xFFFCA5A5),
                            ),
                          ),
                        ),
                    ],
                  ),
                ),
                // Fitch 1952 horizontal `+───` hypothesis bar separating hypotheses from consequences
                if (widget.isLastHypothesisOfScope)
                  Container(
                    height: 1.8,
                    margin: const EdgeInsets.only(top: 2, bottom: 4, right: 24),
                    color: _barColors[c.depth % _barColors.length].withValues(alpha: 0.75),
                  ),
              ],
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
    return OutlinedButton.icon(
      onPressed: onTap,
      icon: Icon(icon, size: 14),
      label: Text(label, style: const TextStyle(fontSize: 11.5)),
    );
  }
}
