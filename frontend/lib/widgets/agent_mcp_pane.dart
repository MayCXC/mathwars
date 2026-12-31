import 'package:flutter/material.dart';
import 'package:flutter/services.dart';

import '../models/models.dart';
import '../services/api_client.dart';
import 'math_view.dart';

/// Built-in Agent & MCP Workbench (`Agent` | `Memory` | `MCP /mcp`).
///
/// Shares the exact same MCP Tools (`step_proof_dag`, `explore_algebra`, `check_proof`,
/// `search_proof_mcts`, `save_memory`, `recall_memory`), MCP Prompts, MCP Resources,
/// and persistent per-solver memory store as external `/mcp` clients, while chaining
/// multi-turn conversation state via Gemini Interactions API `previous_interaction_id`.
class AgentMcpPane extends StatefulWidget {
  const AgentMcpPane({
    super.key,
    required this.api,
    required this.sequent,
    required this.activeNode,
    required this.onDagUpdated,
  });

  final MathWarsApiClient api;
  final SequentModel sequent;
  final ProofNodeModel activeNode;
  final void Function(String activeStateId, List<ProofNodeModel> nodes) onDagUpdated;

  @override
  State<AgentMcpPane> createState() => _AgentMcpPaneState();
}

class _ChatTurn {
  _ChatTurn({
    required this.role,
    required this.text,
    this.toolTraces = const [],
    this.isError = false,
  });

  final String role; // 'user' | 'agent'
  final String text;
  final List<Map<String, dynamic>> toolTraces;
  final bool isError;
}

class _AgentMcpPaneState extends State<AgentMcpPane> {
  int _subTab = 0; // 0 = Agent + Prompts, 1 = Persistent Memory, 2 = MCP Catalog
  final TextEditingController _chatCtrl = TextEditingController();
  final TextEditingController _memTitleCtrl = TextEditingController();
  final TextEditingController _memContentCtrl = TextEditingController();
  final TextEditingController _memFormulaCtrl = TextEditingController();

  final List<_ChatTurn> _turns = [];
  List<Map<String, dynamic>> _memories = [];
  Map<String, dynamic>? _catalog;
  String? _prevInteractionId;
  bool _busy = false;

  @override
  void initState() {
    super.initState();
    _loadCatalogAndMemory();
  }

  @override
  void didUpdateWidget(covariant AgentMcpPane oldWidget) {
    super.didUpdateWidget(oldWidget);
    if (oldWidget.sequent.id != widget.sequent.id) {
      _prevInteractionId = null;
    }
  }

  @override
  void dispose() {
    _chatCtrl.dispose();
    _memTitleCtrl.dispose();
    _memContentCtrl.dispose();
    _memFormulaCtrl.dispose();
    super.dispose();
  }

  Future<void> _loadCatalogAndMemory() async {
    try {
      final results = await Future.wait([
        widget.api.getMcpCatalog(),
        widget.api.listMemories(),
      ]);
      if (!mounted) return;
      setState(() {
        _catalog = results[0] as Map<String, dynamic>;
        _memories = results[1] as List<Map<String, dynamic>>;
      });
    } catch (_) {}
  }

  Future<void> _sendMessage({String? overrideText, String? promptName}) async {
    final text = (overrideText ?? _chatCtrl.text).trim();
    if (text.isEmpty && promptName == null) return;
    if (overrideText == null) {
      _chatCtrl.clear();
    }
    setState(() {
      _busy = true;
      _turns.add(_ChatTurn(
        role: 'user',
        text: promptName != null ? '[MCP Prompt: $promptName] $text'.trim() : text,
      ));
    });

    try {
      final res = await widget.api.agentChat(
        sequentId: widget.sequent.id,
        stateId: widget.activeNode.stateId,
        message: text.isEmpty ? 'Execute this MCP prompt workflow step by step.' : text,
        promptName: promptName,
        previousInteractionId: _prevInteractionId,
      );
      final traces = ((res['tool_traces'] as List?) ?? const [])
          .map((e) => Map<String, dynamic>.from(e as Map))
          .toList();
      final mems = ((res['memories'] as List?) ?? const [])
          .map((e) => Map<String, dynamic>.from(e as Map))
          .toList();
      final rawNodes = (res['nodes'] as List?) ?? const [];
      final dagNodes = rawNodes
          .map((e) => ProofNodeModel.fromJson(Map<String, dynamic>.from(e as Map)))
          .toList();
      final nextSid = (res['active_state_id'] ?? widget.activeNode.stateId).toString();

      if (!mounted) return;
      setState(() {
        _busy = false;
        _prevInteractionId = res['interaction_id']?.toString();
        _memories = mems;
        _turns.add(_ChatTurn(
          role: 'agent',
          text: (res['reply'] ?? '').toString(),
          toolTraces: traces,
        ));
      });
      if (dagNodes.isNotEmpty) {
        widget.onDagUpdated(nextSid, dagNodes);
      }
    } catch (e) {
      if (!mounted) return;
      setState(() {
        _busy = false;
        _turns.add(_ChatTurn(
          role: 'agent',
          text: e.toString().replaceFirst('Exception: ', ''),
          isError: true,
        ));
      });
    }
  }

  Future<void> _saveManualMemory() async {
    final title = _memTitleCtrl.text.trim();
    final content = _memContentCtrl.text.trim();
    if (title.isEmpty || content.isEmpty) return;
    final updated = await widget.api.createMemory(
      title: title,
      content: content,
      formula: _memFormulaCtrl.text.trim(),
      sequentId: widget.sequent.id,
    );
    _memTitleCtrl.clear();
    _memContentCtrl.clear();
    _memFormulaCtrl.clear();
    if (!mounted) return;
    setState(() => _memories = updated);
  }

  Future<void> _removeMemory(String id) async {
    final updated = await widget.api.deleteMemory(id);
    if (!mounted) return;
    setState(() => _memories = updated);
  }

  @override
  Widget build(BuildContext context) {
    final prompts = ((_catalog?['prompts'] as List?) ?? const [])
        .map((e) => Map<String, dynamic>.from(e as Map))
        .toList();

    return Column(
      crossAxisAlignment: CrossAxisAlignment.stretch,
      children: [
        // Sub-navigation: Agent + Tools | Persistent Memory | MCP Server Inspector
        Container(
          padding: const EdgeInsets.symmetric(horizontal: 12, vertical: 8),
          decoration: const BoxDecoration(
            color: Color(0xFF131822),
            border: Border(bottom: BorderSide(color: Color(0xFF1F2736))),
          ),
          child: Row(
            children: [
              SegmentedButton<int>(
                segments: [
                  const ButtonSegment(value: 0, label: Text('Agent')),
                  ButtonSegment(value: 1, label: Text('Memory (${_memories.length})')),
                  const ButtonSegment(value: 2, label: Text('MCP /mcp')),
                ],
                selected: {_subTab},
                onSelectionChanged: (s) => setState(() => _subTab = s.first),
              ),
              const Spacer(),
              if (_subTab == 0 && _turns.isNotEmpty)
                IconButton(
                  tooltip: 'Reset interaction session',
                  iconSize: 16,
                  onPressed: () => setState(() {
                    _turns.clear();
                    _prevInteractionId = null;
                  }),
                  icon: const Icon(Icons.refresh, color: Color(0xFF94A3B8)),
                ),
            ],
          ),
        ),
        Expanded(
          child: _subTab == 0
              ? _buildAgentView(prompts)
              : (_subTab == 1 ? _buildMemoryView() : _buildMcpCatalogView()),
        ),
      ],
    );
  }

  Widget _buildAgentView(List<Map<String, dynamic>> prompts) {
    return Column(
      crossAxisAlignment: CrossAxisAlignment.stretch,
      children: [
        // Registered MCP Prompt Templates Strip
        if (prompts.isNotEmpty)
          Container(
            padding: const EdgeInsets.symmetric(horizontal: 10, vertical: 6),
            decoration: const BoxDecoration(
              color: Color(0xFF0F141E),
              border: Border(bottom: BorderSide(color: Color(0xFF1F2736))),
            ),
            child: SingleChildScrollView(
              scrollDirection: Axis.horizontal,
              child: Row(
                children: [
                  const Text(
                    'MCP PROMPTS:',
                    style: TextStyle(
                      fontFamily: 'JetBrains Mono',
                      fontSize: 10,
                      fontWeight: FontWeight.w700,
                      color: Color(0xFF64748B),
                    ),
                  ),
                  const SizedBox(width: 8),
                  for (final p in prompts)
                    Padding(
                      padding: const EdgeInsets.only(right: 6),
                      child: ActionChip(
                        visualDensity: VisualDensity.compact,
                        label: Text(
                          (p['title'] ?? p['name'] ?? '').toString(),
                          style: const TextStyle(fontSize: 11),
                        ),
                        onPressed: _busy
                            ? null
                            : () => _sendMessage(
                                  overrideText: '',
                                  promptName: p['name']?.toString(),
                                ),
                      ),
                    ),
                ],
              ),
            ),
          ),

        // Conversation & Observable Tool-Call Execution Feed
        Expanded(
          child: _turns.isEmpty
              ? const Center(
                  child: Padding(
                    padding: EdgeInsets.all(20),
                    child: Text(
                      'Tool-equipped Formal Agent over Gemini Interactions API (`previous_interaction_id`).\n\n'
                      '• Pick an MCP Prompt above, ask to probe countermodels or prove lemmas, or run homoiconic Level-2 ops like `(@add claim "0 <= (a - b)^2" Have "grind")`.\n'
                      '• Tool calls (`explore_algebra`, `step_proof_dag`, `check_proof`, `search_proof_mcts`, `save_memory`) mutate the live Proof-DAG and display verifiable traces.',
                      style: TextStyle(fontSize: 12.5, color: Color(0xFF94A3B8), height: 1.45),
                    ),
                  ),
                )
              : ListView.builder(
                  padding: const EdgeInsets.all(12),
                  itemCount: _turns.length,
                  itemBuilder: (context, idx) {
                    final t = _turns[idx];
                    final isUser = t.role == 'user';
                    return Container(
                      margin: const EdgeInsets.only(bottom: 10),
                      padding: const EdgeInsets.all(10),
                      decoration: BoxDecoration(
                        color: isUser
                            ? const Color(0xFF172030)
                            : (t.isError ? const Color(0xFF2B1218) : const Color(0xFF131822)),
                        borderRadius: BorderRadius.circular(6),
                        border: Border.all(
                          color: t.isError ? const Color(0xFFF87171) : const Color(0xFF1F2736),
                        ),
                      ),
                      child: Column(
                        crossAxisAlignment: CrossAxisAlignment.start,
                        children: [
                          Text(
                            isUser ? 'SOLVER' : 'AGENT · INTERACTIONS API',
                            style: TextStyle(
                              fontFamily: 'JetBrains Mono',
                              fontSize: 10,
                              fontWeight: FontWeight.w700,
                              color: isUser ? const Color(0xFF38BDF8) : const Color(0xFF34D399),
                            ),
                          ),
                          if (t.toolTraces.isNotEmpty) ...[
                            const SizedBox(height: 6),
                            Wrap(
                              spacing: 6,
                              runSpacing: 6,
                              children: [
                                for (final tr in t.toolTraces)
                                  Container(
                                    padding: const EdgeInsets.symmetric(horizontal: 7, vertical: 3),
                                    decoration: BoxDecoration(
                                      color: const Color(0xFF0B0E14),
                                      borderRadius: BorderRadius.circular(4),
                                      border: Border.all(color: const Color(0xFF283449)),
                                    ),
                                    child: Text(
                                      '⚙ ${tr['tool']}(${(tr['arguments'] as Map?)?.values.join(", ") ?? ""})',
                                      style: const TextStyle(
                                        fontFamily: 'JetBrains Mono',
                                        fontSize: 10.5,
                                        color: Color(0xFFFBBF24),
                                      ),
                                    ),
                                  ),
                              ],
                            ),
                          ],
                          const SizedBox(height: 6),
                          SelectableText(
                            t.text,
                            style: TextStyle(
                              fontSize: 12.5,
                              height: 1.4,
                              color: t.isError ? const Color(0xFFFCA5A5) : const Color(0xFFE2E8F0),
                            ),
                          ),
                        ],
                      ),
                    );
                  },
                ),
        ),

        // Input Box
        Container(
          padding: const EdgeInsets.all(10),
          decoration: const BoxDecoration(
            color: Color(0xFF131822),
            border: Border(top: BorderSide(color: Color(0xFF1F2736))),
          ),
          child: Row(
            children: [
              Expanded(
                child: TextField(
                  controller: _chatCtrl,
                  style: const TextStyle(fontSize: 12.5),
                  decoration: const InputDecoration(
                    isDense: true,
                    hintText: 'Ask agent with MCP tools or run (@add ...), (@invert ...)',
                    border: OutlineInputBorder(),
                    contentPadding: EdgeInsets.symmetric(horizontal: 10, vertical: 8),
                  ),
                  onSubmitted: (_) => _sendMessage(),
                ),
              ),
              const SizedBox(width: 8),
              FilledButton(
                onPressed: _busy ? null : () => _sendMessage(),
                child: Text(_busy ? '...' : 'Send'),
              ),
            ],
          ),
        ),
      ],
    );
  }

  Widget _buildMemoryView() {
    return Column(
      crossAxisAlignment: CrossAxisAlignment.stretch,
      children: [
        Container(
          padding: const EdgeInsets.all(12),
          decoration: const BoxDecoration(
            color: Color(0xFF0F141E),
            border: Border(bottom: BorderSide(color: Color(0xFF1F2736))),
          ),
          child: Column(
            crossAxisAlignment: CrossAxisAlignment.stretch,
            children: [
              Row(
                children: [
                  Expanded(
                    child: TextField(
                      controller: _memTitleCtrl,
                      style: const TextStyle(fontSize: 12),
                      decoration: const InputDecoration(
                        isDense: true,
                        hintText: 'Title (e.g. Square non-negativity)',
                        border: OutlineInputBorder(),
                        contentPadding: EdgeInsets.symmetric(horizontal: 8, vertical: 7),
                      ),
                    ),
                  ),
                  const SizedBox(width: 6),
                  Expanded(
                    child: TextField(
                      controller: _memFormulaCtrl,
                      style: const TextStyle(fontFamily: 'JetBrains Mono', fontSize: 12),
                      decoration: const InputDecoration(
                        isDense: true,
                        hintText: 'Formula (e.g. 0 <= (a - b)^2)',
                        border: OutlineInputBorder(),
                        contentPadding: EdgeInsets.symmetric(horizontal: 8, vertical: 7),
                      ),
                    ),
                  ),
                ],
              ),
              const SizedBox(height: 6),
              Row(
                children: [
                  Expanded(
                    child: TextField(
                      controller: _memContentCtrl,
                      style: const TextStyle(fontSize: 12),
                      decoration: const InputDecoration(
                        isDense: true,
                        hintText: 'Reusable tactic note or countermodel witness...',
                        border: OutlineInputBorder(),
                        contentPadding: EdgeInsets.symmetric(horizontal: 8, vertical: 7),
                      ),
                      onSubmitted: (_) => _saveManualMemory(),
                    ),
                  ),
                  const SizedBox(width: 6),
                  FilledButton.tonal(
                    onPressed: _saveManualMemory,
                    child: const Text('Save'),
                  ),
                ],
              ),
            ],
          ),
        ),
        Expanded(
          child: _memories.isEmpty
              ? const Center(
                  child: Text(
                    'No saved solver memories yet.\nNotes saved here or via the MCP `save_memory` tool persist across Sequents.',
                    textAlign: TextAlign.center,
                    style: TextStyle(fontSize: 12.5, color: Color(0xFF64748B)),
                  ),
                )
              : ListView.builder(
                  padding: const EdgeInsets.all(12),
                  itemCount: _memories.length,
                  itemBuilder: (context, idx) {
                    final m = _memories[idx];
                    final mj = m['math_json'];
                    return Container(
                      margin: const EdgeInsets.only(bottom: 8),
                      padding: const EdgeInsets.all(10),
                      decoration: BoxDecoration(
                        color: const Color(0xFF131822),
                        borderRadius: BorderRadius.circular(6),
                        border: Border.all(color: const Color(0xFF1F2736)),
                      ),
                      child: Column(
                        crossAxisAlignment: CrossAxisAlignment.start,
                        children: [
                          Row(
                            children: [
                              Expanded(
                                child: Text(
                                  (m['title'] ?? 'Note').toString(),
                                  style: const TextStyle(fontWeight: FontWeight.w700, fontSize: 12.5),
                                ),
                              ),
                              IconButton(
                                iconSize: 14,
                                padding: EdgeInsets.zero,
                                constraints: const BoxConstraints(minWidth: 22, minHeight: 22),
                                onPressed: () => _removeMemory(m['id'].toString()),
                                icon: const Icon(Icons.delete_outline, color: Color(0xFF64748B)),
                              ),
                            ],
                          ),
                          if (mj != null && mj != 'Nothing') ...[
                            const SizedBox(height: 4),
                            MathJsonView(mj, fontSize: 13.5, color: const Color(0xFF93C5FD)),
                          ],
                          const SizedBox(height: 4),
                          Text(
                            (m['content'] ?? '').toString(),
                            style: const TextStyle(fontSize: 12, color: Color(0xFFCBD5E1)),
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

  Widget _buildMcpCatalogView() {
    final tools = ((_catalog?['tools'] as List?) ?? const [])
        .map((e) => Map<String, dynamic>.from(e as Map))
        .toList();
    final prompts = ((_catalog?['prompts'] as List?) ?? const [])
        .map((e) => Map<String, dynamic>.from(e as Map))
        .toList();
    final resources = ((_catalog?['resources'] as List?) ?? const [])
        .map((e) => Map<String, dynamic>.from(e as Map))
        .toList();
    final origin = Uri.base.origin;
    final connectCmd = 'npx add-mcp "$origin/mcp"';

    return ListView(
      padding: const EdgeInsets.all(12),
      children: [
        Container(
          padding: const EdgeInsets.all(10),
          decoration: BoxDecoration(
            color: const Color(0xFF131822),
            borderRadius: BorderRadius.circular(6),
            border: Border.all(color: const Color(0xFF38BDF8).withValues(alpha: 0.35)),
          ),
          child: Column(
            crossAxisAlignment: CrossAxisAlignment.start,
            children: [
              const Text(
                'STATELESS STREAMABLE HTTP MCP ENDPOINT',
                style: TextStyle(
                  fontFamily: 'JetBrains Mono',
                  fontSize: 10.5,
                  fontWeight: FontWeight.w700,
                  color: Color(0xFF38BDF8),
                ),
              ),
              const SizedBox(height: 6),
              Row(
                children: [
                  Expanded(
                    child: SelectableText(
                      connectCmd,
                      style: const TextStyle(
                        fontFamily: 'JetBrains Mono',
                        fontSize: 11.5,
                        color: Color(0xFFE2E8F0),
                      ),
                    ),
                  ),
                  IconButton(
                    tooltip: 'Copy MCP command',
                    iconSize: 15,
                    onPressed: () => Clipboard.setData(ClipboardData(text: connectCmd)),
                    icon: const Icon(Icons.copy, color: Color(0xFF94A3B8)),
                  ),
                ],
              ),
            ],
          ),
        ),
        const SizedBox(height: 12),
        _mcpSectionHeader('TOOLS (${tools.length})'),
        for (final t in tools)
          _mcpCard(title: t['name']?.toString() ?? '', subtitle: t['description']?.toString() ?? ''),
        const SizedBox(height: 10),
        _mcpSectionHeader('PROMPTS (${prompts.length})'),
        for (final p in prompts)
          _mcpCard(title: p['name']?.toString() ?? '', subtitle: p['description']?.toString() ?? ''),
        const SizedBox(height: 10),
        _mcpSectionHeader('RESOURCES (${resources.length})'),
        for (final r in resources)
          _mcpCard(title: r['uri']?.toString() ?? '', subtitle: r['description']?.toString() ?? ''),
      ],
    );
  }

  Widget _mcpSectionHeader(String label) => Padding(
        padding: const EdgeInsets.only(bottom: 6),
        child: Text(
          label,
          style: const TextStyle(
            fontFamily: 'JetBrains Mono',
            fontSize: 10.5,
            fontWeight: FontWeight.w700,
            color: Color(0xFF94A3B8),
          ),
        ),
      );

  Widget _mcpCard({required String title, required String subtitle}) => Container(
        margin: const EdgeInsets.only(bottom: 6),
        padding: const EdgeInsets.all(8),
        decoration: BoxDecoration(
          color: const Color(0xFF131822),
          borderRadius: BorderRadius.circular(5),
          border: Border.all(color: const Color(0xFF1F2736)),
        ),
        child: Column(
          crossAxisAlignment: CrossAxisAlignment.start,
          children: [
            Text(
              title,
              style: const TextStyle(
                fontFamily: 'JetBrains Mono',
                fontSize: 11.5,
                fontWeight: FontWeight.w600,
                color: Color(0xFFF8FAFC),
              ),
            ),
            const SizedBox(height: 2),
            Text(
              subtitle,
              style: const TextStyle(fontSize: 11.5, color: Color(0xFF94A3B8)),
            ),
          ],
        ),
      );
}
