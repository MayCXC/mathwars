import 'package:flutter/material.dart';

import 'models/models.dart';
import 'services/api_client.dart';
import 'services/dag_stream.dart';
import 'widgets/agent_mcp_pane.dart';
import 'widgets/algebra_repl.dart';
import 'widgets/fitch_editor.dart';
import 'widgets/sequent_studio.dart';
import 'widgets/solutions_gallery.dart';

void main() {
  runApp(const MathWarsApp());
}

class MathWarsApp extends StatelessWidget {
  const MathWarsApp({super.key});

  @override
  Widget build(BuildContext context) {
    final baseTheme = ThemeData.dark(useMaterial3: true);
    return MaterialApp(
      title: 'MathWars',
      debugShowCheckedModeBanner: false,
      theme: baseTheme.copyWith(
        scaffoldBackgroundColor: const Color(0xFF0B0E14),
        textTheme: baseTheme.textTheme.apply(
          fontFamilyFallback: const ['Noto Sans Math'],
        ),
        colorScheme: const ColorScheme.dark(
          primary: Color(0xFF38BDF8),
          secondary: Color(0xFF34D399),
          surface: Color(0xFF131822),
        ),
      ),
      home: const ArenaShell(),
    );
  }
}

class ArenaShell extends StatefulWidget {
  const ArenaShell({super.key});

  @override
  State<ArenaShell> createState() => _ArenaShellState();
}

class _ArenaShellState extends State<ArenaShell> {
  final MathWarsApiClient _api = MathWarsApiClient();
  late final ProofDagStreamService _dagStream = ProofDagStreamService(api: _api);

  List<SequentModel> _sequents = [];
  SequentModel? _selectedSequent;
  String? _selectedStateId;
  ProofNodeModel? _fallbackNode;

  Map<String, dynamic>? _aiSuggestion;
  String? _lastInteractionId;
  String _replExpressionOverride = '';
  bool _loadingSequents = true;
  bool _verifying = false;
  bool _mctsBusy = false;
  bool _aiBusy = false;
  int _rightTab = 0; // 0 = Explanaria Domain & Algebra, 1 = Solutions
  int _galleryTick = 0;
  String? _loadError;

  @override
  void initState() {
    super.initState();
    _loadSequents();
  }

  @override
  void dispose() {
    _dagStream.dispose();
    super.dispose();
  }

  Future<void> _loadSequents({String? selectId}) async {
    setState(() {
      _loadingSequents = true;
      _loadError = null;
    });
    try {
      final list = await _api.listSequents();
      if (!mounted) return;
      setState(() {
        _sequents = list;
        _loadingSequents = false;
      });
      if (list.isNotEmpty) {
        final target = selectId != null
            ? list.firstWhere((s) => s.id == selectId, orElse: () => list.first)
            : (_selectedSequent ?? list.first);
        await _selectSequent(target.id);
      }
    } catch (e) {
      if (!mounted) return;
      setState(() {
        _loadingSequents = false;
        _loadError = e.toString().replaceFirst('Exception: ', '');
      });
    }
  }

  Future<void> _selectSequent(String sequentId) async {
    final detail = await _api.getSequent(sequentId);
    if (!mounted) return;
    final initialNode = ProofNodeModel(
      stateId: detail.rootStateId.isNotEmpty ? detail.rootStateId : 'root',
      sequentId: detail.id,
      op: const ['@init'],
      visits: 0,
      valueSum: 0.0,
      childrenIds: const [],
      sheet: detail.starterSheet ?? SheetModel.empty(),
      leanBody: detail.starterLean,
    );
    setState(() {
      _selectedSequent = detail;
      _selectedStateId = initialNode.stateId;
      _fallbackNode = initialNode;
      _replExpressionOverride = detail.replExpression;
      _aiSuggestion = null;
      _lastInteractionId = null;
    });
  }

  Future<void> _dispatchOp(ProofNodeModel current, dynamic op, {bool verifyKernel = false}) async {
    final seq = _selectedSequent;
    if (seq == null) return;
    setState(() => _verifying = verifyKernel);
    try {
      final res = await _api.stepDag(
        sequentId: seq.id,
        parentStateId: current.stateId,
        op: op,
        verifyKernel: verifyKernel,
      );
      if (!mounted) return;
      setState(() {
        _selectedStateId = res.node.stateId;
        _fallbackNode = res.node;
        _verifying = false;
        _aiSuggestion = null;
      });
      _dagStream.publishLocalNodes(seq.id, res.nodes);
    } catch (e) {
      if (!mounted) return;
      setState(() => _verifying = false);
      ScaffoldMessenger.of(context).showSnackBar(
        SnackBar(content: Text(e.toString().replaceFirst('Exception: ', ''))),
      );
    }
  }

  Future<void> _runMcts(ProofNodeModel current) async {
    final seq = _selectedSequent;
    if (seq == null) return;
    setState(() => _mctsBusy = true);
    try {
      final res = await _api.searchDagMcts(
        sequentId: seq.id,
        rootStateId: current.stateId,
        rollouts: 2,
      );
      final nodes = ((res['nodes'] as List?) ?? const [])
          .map((e) => ProofNodeModel.fromJson(Map<String, dynamic>.from(e as Map)))
          .toList();
      final winId = res['winning_state_id']?.toString();
      if (!mounted) return;
      setState(() {
        _mctsBusy = false;
        if (winId != null && winId.isNotEmpty) {
          _selectedStateId = winId;
        }
      });
      _dagStream.publishLocalNodes(seq.id, nodes);
    } catch (e) {
      if (!mounted) return;
      setState(() => _mctsBusy = false);
    }
  }

  Future<void> _checkOrSubmit(ProofNodeModel current, {required bool submit}) async {
    final seq = _selectedSequent;
    if (seq == null) return;
    setState(() => _verifying = true);
    try {
      final res = submit
          ? await _api.submitProof(
              sequentId: seq.id,
              stateId: current.stateId,
              sheet: current.sheet,
              leanBody: current.leanBody,
            )
          : await _api.verifyProof(
              sequentId: seq.id,
              stateId: current.stateId,
              sheet: current.sheet,
              leanBody: current.leanBody,
              allowSorry: true,
            );
      final ver = VerificationResultModel.fromJson(
        Map<String, dynamic>.from(res['verification'] as Map),
      );
      final updatedSheet = res['sheet'] is Map
          ? SheetModel.fromJson(Map<String, dynamic>.from(res['sheet'] as Map))
          : current.sheet;
      final updatedNode = ProofNodeModel(
        stateId: current.stateId,
        sequentId: current.sequentId,
        parentId: current.parentId,
        op: current.op,
        visits: current.visits,
        valueSum: current.valueSum,
        childrenIds: current.childrenIds,
        sheet: updatedSheet,
        leanBody: (res['lean_body'] ?? current.leanBody).toString(),
        verification: ver,
      );
      final refreshedNodes = await _api.getSequentDag(seq.id);
      if (!mounted) return;
      setState(() {
        _fallbackNode = updatedNode;
        _verifying = false;
        if (submit && res['accepted'] == true) {
          seq.solved = true;
          for (final s in _sequents) {
            if (s.id == seq.id) s.solved = true;
          }
          _galleryTick++;
          _rightTab = 2;
        }
      });
      _dagStream.publishLocalNodes(
        seq.id,
        refreshedNodes.map((n) => n.stateId == updatedNode.stateId ? updatedNode : n).toList(),
      );
    } catch (e) {
      if (!mounted) return;
      setState(() => _verifying = false);
    }
  }

  Future<void> _compileStep(ProofNodeModel current, String stepIntent) async {
    final seq = _selectedSequent;
    if (seq == null) return;
    setState(() => _aiBusy = true);
    try {
      final res = await _api.compileStep(
        sequentId: seq.id,
        currentLeanBody: current.leanBody,
        stepRequest: stepIntent,
        kernelError: current.verification?.errorReason ?? '',
        previousInteractionId: _lastInteractionId,
      );
      if (!mounted) return;
      setState(() {
        _aiSuggestion = res;
        _lastInteractionId = res['interaction_id']?.toString();
        _aiBusy = false;
      });
    } catch (e) {
      if (!mounted) return;
      setState(() {
        _aiBusy = false;
        _aiSuggestion = {
          'lean_tactic': '',
          'explanation': e.toString().replaceFirst('Exception: ', ''),
        };
      });
    }
  }

  Future<void> _openSequentStudio() async {
    final created = await showDialog<SequentModel?>(
      context: context,
      builder: (_) => SequentStudioDialog(api: _api),
    );
    if (created != null) {
      await _loadSequents(selectId: created.id);
    }
  }

  @override
  Widget build(BuildContext context) {
    final seq = _selectedSequent;
    return Scaffold(
      appBar: AppBar(
        backgroundColor: const Color(0xFF0F141E),
        elevation: 0,
        title: const Row(
          children: [
            Text(
              'MATHWARS',
              style: TextStyle(
                fontFamily: 'JetBrains Mono',
                fontWeight: FontWeight.w800,
                letterSpacing: 1.8,
                fontSize: 16,
              ),
            ),
            SizedBox(width: 12),
            Text(
              'Homoiconic Fitch · Explanaria · Belnap A4 · Lean 4',
              style: TextStyle(fontSize: 12.5, color: Color(0xFF64748B)),
            ),
          ],
        ),
        actions: [
          TextButton.icon(
            onPressed: _openSequentStudio,
            icon: const Icon(Icons.auto_awesome, size: 16),
            label: const Text('Sequent Studio'),
          ),
          const SizedBox(width: 12),
        ],
      ),
      body: _loadingSequents
          ? const Center(child: CircularProgressIndicator())
          : _loadError != null
              ? Center(child: Text('Backend error: $_loadError'))
              : ProofDagQueryBuilder(
                  service: _dagStream,
                  sequentId: seq?.id ?? '',
                  builder: (context, snapshot) {
                    final dagNodes = snapshot.nodes.isNotEmpty
                        ? snapshot.nodes
                        : (_fallbackNode != null ? [_fallbackNode!] : const <ProofNodeModel>[]);
                    ProofNodeModel? activeNode;
                    if (dagNodes.isNotEmpty) {
                      activeNode = dagNodes.firstWhere(
                        (n) => n.stateId == _selectedStateId,
                        orElse: () => _fallbackNode ?? dagNodes.last,
                      );
                      if (_fallbackNode != null &&
                          _fallbackNode!.stateId == activeNode.stateId &&
                          _fallbackNode!.verification != null &&
                          activeNode.verification == null) {
                        activeNode = _fallbackNode;
                      }
                    } else {
                      activeNode = _fallbackNode;
                    }

                    return Row(
                      children: [
                        // Left Theories & Sequents Rail
                        SizedBox(
                          width: 248,
                          child: Container(
                            decoration: const BoxDecoration(
                              color: Color(0xFF0F141E),
                              border: Border(right: BorderSide(color: Color(0xFF1F2736))),
                            ),
                            child: ListView(
                              padding: const EdgeInsets.symmetric(vertical: 8),
                              children: _buildTheoryGroups(),
                            ),
                          ),
                        ),

                        // Center Homoiconic Fitch-Spreadsheet & Proof-DAG Workbench
                        Expanded(
                          flex: 5,
                          child: (seq == null || activeNode == null)
                              ? const SizedBox.shrink()
                              : FitchWorkbench(
                                  sequent: seq,
                                  activeNode: activeNode,
                                  dagNodes: dagNodes,
                                  busy: _verifying,
                                  mctsBusy: _mctsBusy,
                                  aiBusy: _aiBusy,
                                  aiSuggestion: _aiSuggestion,
                                  onDispatchOp: (op, {verifyKernel = false}) =>
                                      _dispatchOp(activeNode!, op, verifyKernel: verifyKernel),
                                  onSelectDagNode: (target) => setState(() {
                                    _selectedStateId = target.stateId;
                                    _fallbackNode = target;
                                  }),
                                  onRunMcts: () => _runMcts(activeNode!),
                                  onCheck: () => _checkOrSubmit(activeNode!, submit: false),
                                  onSubmit: () => _checkOrSubmit(activeNode!, submit: true),
                                  onCompileStep: (intent) => _compileStep(activeNode!, intent),
                                  onInspectSubexprInRepl: (exprText) => setState(() {
                                    _replExpressionOverride = exprText;
                                    _rightTab = 0;
                                  }),
                                ),
                        ),

                        // Right Pane: Explanaria Domain Grapher / Post-Solve Solutions (Clear vs Clever)
                        Expanded(
                          flex: 4,
                          child: Container(
                            decoration: const BoxDecoration(
                              border: Border(left: BorderSide(color: Color(0xFF1F2736))),
                            ),
                            child: Column(
                              children: [
                                Container(
                                  padding: const EdgeInsets.symmetric(horizontal: 10, vertical: 8),
                                  decoration: const BoxDecoration(
                                    color: Color(0xFF0F141E),
                                    border: Border(bottom: BorderSide(color: Color(0xFF1F2736))),
                                  ),
                                  child: Row(
                                    children: [
                                      SegmentedButton<int>(
                                        segments: const [
                                          ButtonSegment(value: 0, label: Text('Explanaria')),
                                          ButtonSegment(value: 1, label: Text('Agent · MCP')),
                                          ButtonSegment(value: 2, label: Text('Solutions')),
                                        ],
                                        selected: {_rightTab},
                                        onSelectionChanged: (s) => setState(() => _rightTab = s.first),
                                      ),
                                    ],
                                  ),
                                ),
                                Expanded(
                                  child: (seq == null || activeNode == null)
                                      ? const SizedBox.shrink()
                                      : _rightTab == 0
                                          ? AlgebraReplPane(
                                              api: _api,
                                              initialExpression: _replExpressionOverride,
                                              sheet: activeNode.sheet,
                                              onPromoteStep: (stepTac) {
                                                final cur = activeNode!;
                                                final nextLean = cur.leanBody.trim().isEmpty
                                                    ? '  $stepTac'
                                                    : '${cur.leanBody.trimRight()}\n  $stepTac';
                                                _dispatchOp(cur, ['@lean', nextLean]);
                                              },
                                            )
                                          : _rightTab == 1
                                              ? AgentMcpPane(
                                                  api: _api,
                                                  sequent: seq,
                                                  activeNode: activeNode,
                                                  onDagUpdated: (nextStateId, nodes) {
                                                    setState(() => _selectedStateId = nextStateId);
                                                    _dagStream.publishLocalNodes(seq.id, nodes);
                                                  },
                                                )
                                              : SolutionsGalleryPane(
                                                  api: _api,
                                                  sequent: seq,
                                                  refreshTick: _galleryTick,
                                                ),
                                ),
                              ],
                            ),
                          ),
                        ),
                      ],
                    );
                  },
                ),
    );
  }

  List<Widget> _buildTheoryGroups() {
    final theories = <String, List<SequentModel>>{};
    for (final s in _sequents) {
      theories.putIfAbsent(s.theory, () => []).add(s);
    }
    final widgets = <Widget>[];
    for (final entry in theories.entries) {
      widgets.add(
        Padding(
          padding: const EdgeInsets.fromLTRB(12, 12, 12, 4),
          child: Text(
            entry.key.toUpperCase(),
            style: const TextStyle(
              fontSize: 10.5,
              fontWeight: FontWeight.w700,
              letterSpacing: 1.0,
              color: Color(0xFF64748B),
            ),
          ),
        ),
      );
      for (final s in entry.value) {
        final active = _selectedSequent?.id == s.id;
        widgets.add(
          InkWell(
            onTap: () => _selectSequent(s.id),
            child: Container(
              padding: const EdgeInsets.symmetric(horizontal: 12, vertical: 8),
              color: active ? const Color(0xFF172030) : Colors.transparent,
              child: Row(
                children: [
                  Icon(
                    s.solved ? Icons.check_circle : Icons.circle_outlined,
                    size: 14,
                    color: s.solved ? const Color(0xFF34D399) : const Color(0xFF475569),
                  ),
                  const SizedBox(width: 8),
                  Expanded(
                    child: Text(
                      s.title,
                      maxLines: 1,
                      overflow: TextOverflow.ellipsis,
                      style: TextStyle(
                        fontSize: 12.5,
                        fontWeight: active ? FontWeight.w600 : FontWeight.w400,
                        color: active ? const Color(0xFFF8FAFC) : const Color(0xFFCBD5E1),
                      ),
                    ),
                  ),
                  const SizedBox(width: 6),
                  Text(
                    'T${s.tier}',
                    style: const TextStyle(
                      fontFamily: 'JetBrains Mono',
                      fontSize: 11,
                      color: Color(0xFF38BDF8),
                    ),
                  ),
                ],
              ),
            ),
          ),
        );
      }
    }
    return widgets;
  }
}
