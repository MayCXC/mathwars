import 'package:flutter/material.dart';

import 'models/models.dart';
import 'services/api_client.dart';
import 'widgets/algebra_repl.dart';
import 'widgets/fitch_editor.dart';
import 'widgets/kata_studio.dart';
import 'widgets/solutions_gallery.dart';

void main() {
  runApp(const MathWarsApp());
}

class MathWarsApp extends StatelessWidget {
  const MathWarsApp({super.key});

  @override
  Widget build(BuildContext context) {
    return MaterialApp(
      title: 'MathWars',
      debugShowCheckedModeBanner: false,
      theme: ThemeData.dark(useMaterial3: true).copyWith(
        scaffoldBackgroundColor: const Color(0xFF0B0E14),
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
  List<KataModel> _katas = [];
  KataModel? _selectedKata;
  FitchScope _fitchRoot = FitchScope(id: 's_root');
  String _leanBody = '';
  VerificationResultModel? _verification;
  Map<String, dynamic>? _aiSuggestion;
  String? _lastInteractionId;
  bool _loadingKatas = true;
  bool _verifying = false;
  bool _aiBusy = false;
  int _rightTab = 0; // 0 = Applied Algebra REPL, 1 = Solutions Gallery
  int _galleryTick = 0;
  String? _loadError;

  @override
  void initState() {
    super.initState();
    _loadKatas();
  }

  Future<void> _loadKatas({String? selectId}) async {
    setState(() {
      _loadingKatas = true;
      _loadError = null;
    });
    try {
      final list = await _api.listKatas();
      if (!mounted) return;
      setState(() {
        _katas = list;
        _loadingKatas = false;
      });
      if (list.isNotEmpty) {
        final target = selectId != null
            ? list.firstWhere((k) => k.id == selectId, orElse: () => list.first)
            : (_selectedKata ?? list.first);
        await _selectKata(target.id);
      }
    } catch (e) {
      if (!mounted) return;
      setState(() {
        _loadingKatas = false;
        _loadError = e.toString().replaceFirst('Exception: ', '');
      });
    }
  }

  Future<void> _selectKata(String kataId) async {
    final detail = await _api.getKata(kataId);
    if (!mounted) return;
    setState(() {
      _selectedKata = detail;
      _fitchRoot = detail.starterFitch ?? FitchScope(id: 's_root');
      _leanBody = detail.starterLean;
      _verification = null;
      _aiSuggestion = null;
      _lastInteractionId = null;
    });
  }

  Future<void> _syncFitchToLean() async {
    final kata = _selectedKata;
    if (kata == null) return;
    final res = await _api.syncFitch(
      theoremSignature: kata.theoremSignature,
      fitchTree: _fitchRoot,
    );
    if (!mounted) return;
    setState(() => _leanBody = (res['lean_body'] ?? '').toString());
  }

  Future<void> _syncLeanToFitch() async {
    final kata = _selectedKata;
    if (kata == null) return;
    final res = await _api.syncFitch(
      theoremSignature: kata.theoremSignature,
      leanBody: _leanBody,
    );
    if (!mounted) return;
    if (res['fitch_tree'] is Map) {
      setState(() {
        _fitchRoot = FitchScope.fromJson(Map<String, dynamic>.from(res['fitch_tree'] as Map));
      });
    }
  }

  Future<void> _check({required bool submit}) async {
    final kata = _selectedKata;
    if (kata == null) return;
    setState(() => _verifying = true);
    try {
      final res = submit
          ? await _api.submitProof(kataId: kata.id, fitchTree: _fitchRoot, leanBody: _leanBody)
          : await _api.verifyProof(
              kataId: kata.id,
              fitchTree: _fitchRoot,
              leanBody: _leanBody,
              allowSorry: true,
            );
      final ver = VerificationResultModel.fromJson(
        Map<String, dynamic>.from(res['verification'] as Map),
      );
      if (!mounted) return;
      setState(() {
        _verification = ver;
        _leanBody = (res['lean_body'] ?? _leanBody).toString();
        _verifying = false;
        if (submit && res['accepted'] == true) {
          kata.solved = true;
          for (final k in _katas) {
            if (k.id == kata.id) k.solved = true;
          }
          _galleryTick++;
          _rightTab = 1;
        }
      });
    } catch (e) {
      if (!mounted) return;
      setState(() {
        _verifying = false;
        _verification = VerificationResultModel(
          verified: false,
          kernelAvailable: false,
          elapsedMs: 0,
          axioms: const [],
          constructive: false,
          diagnostics: const [],
          goalSummary: '',
          errorReason: e.toString().replaceFirst('Exception: ', ''),
        );
      });
    }
  }

  Future<void> _compileStep(String stepIntent, {bool deep = false}) async {
    final kata = _selectedKata;
    if (kata == null) return;
    setState(() => _aiBusy = true);
    try {
      await _syncFitchToLean();
      final res = await _api.compileStep(
        kataId: kata.id,
        currentLeanBody: _leanBody,
        stepRequest: stepIntent,
        kernelError: _verification?.errorReason ?? '',
        previousInteractionId: _lastInteractionId,
        deep: deep,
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

  void _insertLeanStep(String tactic) {
    final next = _leanBody.trim().isEmpty ? '  $tactic' : '${_leanBody.trimRight()}\n  $tactic';
    setState(() {
      _leanBody = next;
      _aiSuggestion = null;
    });
    _syncLeanToFitch();
  }

  Future<void> _openKataStudio() async {
    final created = await showDialog<KataModel?>(
      context: context,
      builder: (_) => KataStudioDialog(api: _api),
    );
    if (created != null) {
      await _loadKatas(selectId: created.id);
    }
  }

  @override
  Widget build(BuildContext context) {
    final kata = _selectedKata;
    return Scaffold(
      appBar: AppBar(
        backgroundColor: const Color(0xFF0F141E),
        elevation: 0,
        title: const Row(
          children: [
            Text(
              'MATHWARS',
              style: TextStyle(
                fontFamily: 'monospace',
                fontWeight: FontWeight.w800,
                letterSpacing: 1.8,
                fontSize: 16,
              ),
            ),
            SizedBox(width: 12),
            Text(
              'Fitch · Applied Algebra · Lean 4 Kernel',
              style: TextStyle(fontSize: 12.5, color: Color(0xFF64748B)),
            ),
          ],
        ),
        actions: [
          TextButton.icon(
            onPressed: _openKataStudio,
            icon: const Icon(Icons.auto_awesome, size: 16),
            label: const Text('Kata Studio'),
          ),
          const SizedBox(width: 12),
        ],
      ),
      body: _loadingKatas
          ? const Center(child: CircularProgressIndicator())
          : _loadError != null
              ? Center(child: Text('Backend error: $_loadError'))
              : Row(
                  children: [
                    // Left Kata Worlds Rail
                    SizedBox(
                      width: 248,
                      child: Container(
                        decoration: const BoxDecoration(
                          color: Color(0xFF0F141E),
                          border: Border(right: BorderSide(color: Color(0xFF1F2736))),
                        ),
                        child: ListView(
                          padding: const EdgeInsets.symmetric(vertical: 8),
                          children: _buildKataGroups(),
                        ),
                      ),
                    ),

                    // Center Interactive Fitch <-> Lean 4 Proof Workbench
                    Expanded(
                      flex: 5,
                      child: kata == null
                          ? const SizedBox.shrink()
                          : FitchWorkbench(
                              kata: kata,
                              fitchRoot: _fitchRoot,
                              leanBody: _leanBody,
                              verification: _verification,
                              busy: _verifying,
                              aiBusy: _aiBusy,
                              aiSuggestion: _aiSuggestion,
                              onFitchChanged: () => setState(() {}),
                              onLeanChanged: (v) => _leanBody = v,
                              onSyncToLean: _syncFitchToLean,
                              onSyncToFitch: _syncLeanToFitch,
                              onCheck: () => _check(submit: false),
                              onSubmit: () => _check(submit: true),
                              onCompileStep: _compileStep,
                              onApplyAiTactic: _insertLeanStep,
                            ),
                    ),

                    // Right Pane: Applied Algebra REPL / Post-Solve Solutions Gallery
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
                                      ButtonSegment(value: 0, label: Text('Algebra REPL')),
                                      ButtonSegment(value: 1, label: Text('Solutions')),
                                    ],
                                    selected: {_rightTab},
                                    onSelectionChanged: (s) => setState(() => _rightTab = s.first),
                                  ),
                                ],
                              ),
                            ),
                            Expanded(
                              child: kata == null
                                  ? const SizedBox.shrink()
                                  : _rightTab == 0
                                      ? AlgebraReplPane(
                                          api: _api,
                                          initialExpression: kata.replExpression,
                                          onPromoteStep: _insertLeanStep,
                                        )
                                      : SolutionsGalleryPane(
                                          api: _api,
                                          kata: kata,
                                          refreshTick: _galleryTick,
                                        ),
                            ),
                          ],
                        ),
                      ),
                    ),
                  ],
                ),
    );
  }

  List<Widget> _buildKataGroups() {
    final worlds = <String, List<KataModel>>{};
    for (final k in _katas) {
      worlds.putIfAbsent(k.world, () => []).add(k);
    }
    final widgets = <Widget>[];
    for (final entry in worlds.entries) {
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
      for (final k in entry.value) {
        final active = _selectedKata?.id == k.id;
        widgets.add(
          InkWell(
            onTap: () => _selectKata(k.id),
            child: Container(
              padding: const EdgeInsets.symmetric(horizontal: 12, vertical: 8),
              color: active ? const Color(0xFF172030) : Colors.transparent,
              child: Row(
                children: [
                  Icon(
                    k.solved ? Icons.check_circle : Icons.circle_outlined,
                    size: 14,
                    color: k.solved ? const Color(0xFF34D399) : const Color(0xFF475569),
                  ),
                  const SizedBox(width: 8),
                  Expanded(
                    child: Text(
                      k.title,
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
                    '${k.kyu}k',
                    style: const TextStyle(
                      fontFamily: 'monospace',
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
