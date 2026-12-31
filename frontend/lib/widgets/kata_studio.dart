import 'package:flutter/material.dart';

import '../models/models.dart';
import '../services/api_client.dart';

/// Kata Studio dialog: turn a plain-English math conjecture into a Lean 4 kernel-verified Kata.
class KataStudioDialog extends StatefulWidget {
  const KataStudioDialog({super.key, required this.api});

  final MathWarsApiClient api;

  @override
  State<KataStudioDialog> createState() => _KataStudioDialogState();
}

class _KataStudioDialogState extends State<KataStudioDialog> {
  final TextEditingController _promptCtrl = TextEditingController();
  bool _busy = false;
  String? _status;
  KataModel? _created;

  @override
  void dispose() {
    _promptCtrl.dispose();
    super.dispose();
  }

  Future<void> _generate() async {
    final text = _promptCtrl.text.trim();
    if (text.isEmpty) return;
    setState(() {
      _busy = true;
      _status = 'Synthesizing theorem with Gemini Interactions API and verifying in Lean 4...';
    });
    try {
      final res = await widget.api.generateKata(text);
      final ver = VerificationResultModel.fromJson(
        Map<String, dynamic>.from(res['verification'] as Map),
      );
      if (res['published_kata'] is Map) {
        final kata = KataModel.fromJson(Map<String, dynamic>.from(res['published_kata'] as Map));
        setState(() {
          _created = kata;
          _busy = false;
          _status = 'Kernel verified (${ver.elapsedMs}ms) and published!';
        });
      } else {
        setState(() {
          _busy = false;
          _status = 'Draft generated, but Lean 4 kernel rejected reference proof: ${ver.errorReason}';
        });
      }
    } catch (e) {
      setState(() {
        _busy = false;
        _status = e.toString().replaceFirst('Exception: ', '');
      });
    }
  }

  @override
  Widget build(BuildContext context) {
    return AlertDialog(
      backgroundColor: const Color(0xFF131822),
      title: const Text('Kata Studio (Gemini → Lean 4 Kernel)'),
      content: SizedBox(
        width: 520,
        child: Column(
          mainAxisSize: MainAxisSize.min,
          crossAxisAlignment: CrossAxisAlignment.stretch,
          children: [
            const Text(
              'Describe a mathematical identity, inequality, or counterexample challenge. '
              'Gemini drafts the locked Lean 4 signature and reference proof; MathWars publishes '
              'it only if the Lean 4 kernel verifies 0 sorry and standard axioms.',
              style: TextStyle(fontSize: 12.5, color: Color(0xFF94A3B8)),
            ),
            const SizedBox(height: 12),
            TextField(
              controller: _promptCtrl,
              maxLines: 3,
              decoration: const InputDecoration(
                hintText: 'e.g. Prove that for all integers a, b, 4*a*b <= (a + b)^2',
                border: OutlineInputBorder(),
              ),
            ),
            if (_status != null) ...[
              const SizedBox(height: 10),
              Text(
                _status!,
                style: TextStyle(
                  fontSize: 12,
                  color: _created != null ? const Color(0xFF34D399) : const Color(0xFFFBBF24),
                ),
              ),
            ],
          ],
        ),
      ),
      actions: [
        TextButton(
          onPressed: () => Navigator.of(context).pop(_created),
          child: Text(_created != null ? 'Open Kata' : 'Close'),
        ),
        if (_created == null)
          FilledButton(
            onPressed: _busy ? null : _generate,
            child: Text(_busy ? 'Verifying...' : 'Generate & Verify'),
          ),
      ],
    );
  }
}
