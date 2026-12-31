import 'dart:convert';

import 'package:flutter/foundation.dart' show kIsWeb;
import 'package:http/browser_client.dart' if (dart.library.io) 'package:http/http.dart' as http_impl;
import 'package:http/http.dart' as http;

import '../models/models.dart';

class MathWarsApiClient {
  MathWarsApiClient({String? baseUrl})
      : baseUrl = baseUrl ?? const String.fromEnvironment('API_BASE', defaultValue: ''),
        _client = _buildClient();

  final String baseUrl;
  final http.Client _client;

  static http.Client _buildClient() {
    if (kIsWeb) {
      // ignore: avoid_dynamic_calls
      final c = http_impl.BrowserClient();
      c.withCredentials = true;
      return c;
    }
    return http.Client();
  }

  Uri _uri(String path, [Map<String, String>? query]) {
    final full = '$baseUrl$path';
    return Uri.parse(full).replace(queryParameters: query);
  }

  Future<Map<String, dynamic>> _get(String path, [Map<String, String>? query]) async {
    final res = await _client.get(_uri(path, query));
    final body = jsonDecode(res.body) as Map<String, dynamic>;
    if (res.statusCode >= 400) {
      throw Exception(body['detail'] ?? 'Request failed (${res.statusCode})');
    }
    return body;
  }

  Future<Map<String, dynamic>> _post(String path, Map<String, dynamic> payload) async {
    final res = await _client.post(
      _uri(path),
      headers: const {'Content-Type': 'application/json'},
      body: jsonEncode(payload),
    );
    final body = jsonDecode(res.body) as Map<String, dynamic>;
    if (res.statusCode >= 400) {
      throw Exception(body['detail'] ?? 'Request failed (${res.statusCode})');
    }
    return body;
  }

  Future<Map<String, dynamic>> _delete(String path) async {
    final res = await _client.delete(_uri(path));
    final body = jsonDecode(res.body) as Map<String, dynamic>;
    if (res.statusCode >= 400) {
      throw Exception(body['detail'] ?? 'Request failed (${res.statusCode})');
    }
    return body;
  }

  Future<Map<String, dynamic>> getHealth() => _get('/api/health');

  Future<List<SequentModel>> listSequents() async {
    final data = await _get('/api/sequents');
    return ((data['sequents'] as List?) ?? const [])
        .map((e) => SequentModel.fromJson(Map<String, dynamic>.from(e as Map)))
        .toList();
  }

  Future<SequentModel> getSequent(String sequentId) async {
    final data = await _get('/api/sequents/$sequentId');
    return SequentModel.fromJson(data);
  }

  Future<List<ProofNodeModel>> getSequentDag(String sequentId) async {
    final data = await _get('/api/sequents/$sequentId/dag');
    return ((data['nodes'] as List?) ?? const [])
        .map((e) => ProofNodeModel.fromJson(Map<String, dynamic>.from(e as Map)))
        .toList();
  }

  Future<({ProofNodeModel node, List<ProofNodeModel> nodes})> stepDag({
    required String sequentId,
    String? parentStateId,
    required dynamic op,
    bool verifyKernel = false,
  }) async {
    final data = await _post('/api/dag/step', {
      'sequent_id': sequentId,
      'parent_state_id': ?parentStateId,
      'op': op,
      'verify_kernel': verifyKernel,
    });
    final node = ProofNodeModel.fromJson(Map<String, dynamic>.from(data['node'] as Map));
    final nodes = ((data['nodes'] as List?) ?? const [])
        .map((e) => ProofNodeModel.fromJson(Map<String, dynamic>.from(e as Map)))
        .toList();
    return (node: node, nodes: nodes);
  }

  Future<Map<String, dynamic>> searchDagMcts({
    required String sequentId,
    required String rootStateId,
    int rollouts = 2,
  }) =>
      _post('/api/dag/mcts', {
        'sequent_id': sequentId,
        'root_state_id': rootStateId,
        'rollouts': rollouts,
      });

  Future<Map<String, dynamic>> syncSheet({
    required String theoremName,
    required String theoremSignature,
    String? leanBody,
    String? homoiconicFitch,
    SheetModel? sheet,
  }) =>
      _post('/api/sheet/sync', {
        'theorem_name': theoremName,
        'theorem_signature': theoremSignature,
        'lean_body': ?leanBody,
        'homoiconic_fitch': ?homoiconicFitch,
        if (sheet != null) 'sheet': sheet.toJson(),
      });

  Future<AlgebraEvalResult> evalAlgebra({
    required String expression,
    Map<String, double> params = const {},
    double xMin = -8.0,
    double xMax = 8.0,
  }) async {
    final data = await _post('/api/algebra/eval', {
      'expression': expression,
      'params': params,
      'x_min': xMin,
      'x_max': xMax,
    });
    return AlgebraEvalResult.fromJson(data);
  }

  Future<Map<String, dynamic>> verifyProof({
    required String sequentId,
    String? stateId,
    String? leanBody,
    SheetModel? sheet,
    bool allowSorry = true,
  }) =>
      _post('/api/proof/verify', {
        'sequent_id': sequentId,
        'state_id': ?stateId,
        'lean_body': ?leanBody,
        if (sheet != null) 'sheet': sheet.toJson(),
        'allow_sorry': allowSorry,
      });

  Future<Map<String, dynamic>> submitProof({
    required String sequentId,
    String? stateId,
    String? leanBody,
    SheetModel? sheet,
    String authorLabel = '',
    String commentary = '',
  }) =>
      _post('/api/proof/submit', {
        'sequent_id': sequentId,
        'state_id': ?stateId,
        'lean_body': ?leanBody,
        if (sheet != null) 'sheet': sheet.toJson(),
        'author_label': authorLabel,
        'commentary': commentary,
        'channel': 'web',
      });

  Future<SolutionsResponseModel> getSolutions({
    required String sequentId,
    String axis = 'balanced',
    double mmrLambda = 0.72,
  }) async {
    final data = await _get('/api/sequents/$sequentId/solutions', {
      'axis': axis,
      'mmr_lambda': mmrLambda.toStringAsFixed(2),
    });
    return SolutionsResponseModel.fromJson(data);
  }

  Future<Map<String, dynamic>> voteSolution({
    required String solutionId,
    required String axis,
    double value = 1.0,
  }) =>
      _post('/api/solutions/$solutionId/vote', {'axis': axis, 'value': value});

  Future<Map<String, dynamic>> compileStep({
    required String sequentId,
    required String currentLeanBody,
    required String stepRequest,
    String kernelError = '',
    String? previousInteractionId,
    bool deep = false,
  }) =>
      _post('/api/ai/compile-step', {
        'sequent_id': sequentId,
        'current_lean_body': currentLeanBody,
        'step_request': stepRequest,
        'kernel_error': kernelError,
        'previous_interaction_id': ?previousInteractionId,
        'deep': deep,
      });

  Future<Map<String, dynamic>> annotateProof({
    required String sequentId,
    required String leanBody,
  }) =>
      _post('/api/ai/annotate-proof', {'sequent_id': sequentId, 'lean_body': leanBody});

  Future<Map<String, dynamic>> generateSequent(String topicPrompt) =>
      _post('/api/ai/generate-sequent', {'topic_prompt': topicPrompt});

  Future<Map<String, dynamic>> getMcpCatalog() => _get('/api/mcp/catalog');

  Future<String> getMcpPrompt({
    required String promptName,
    required String sequentId,
    String stateId = '',
  }) async {
    final res = await _get('/api/mcp/prompts/$promptName', {
      'sequent_id': sequentId,
      if (stateId.isNotEmpty) 'state_id': stateId,
    });
    return (res['rendered'] ?? '').toString();
  }

  Future<List<Map<String, dynamic>>> listMemories({String query = ''}) async {
    final res = await _get('/api/memory', query.isNotEmpty ? {'query': query} : null);
    return ((res['memories'] as List?) ?? const [])
        .map((e) => Map<String, dynamic>.from(e as Map))
        .toList();
  }

  Future<List<Map<String, dynamic>>> createMemory({
    required String title,
    required String content,
    String formula = '',
    String sequentId = '',
  }) async {
    final res = await _post('/api/memory', {
      'title': title,
      'content': content,
      'formula': formula,
      'sequent_id': sequentId,
    });
    return ((res['memories'] as List?) ?? const [])
        .map((e) => Map<String, dynamic>.from(e as Map))
        .toList();
  }

  Future<List<Map<String, dynamic>>> deleteMemory(String memoryId) async {
    final res = await _delete('/api/memory/$memoryId');
    return ((res['memories'] as List?) ?? const [])
        .map((e) => Map<String, dynamic>.from(e as Map))
        .toList();
  }

  Future<Map<String, dynamic>> agentChat({
    required String sequentId,
    required String stateId,
    required String message,
    String? promptName,
    String? previousInteractionId,
    bool deep = false,
  }) =>
      _post('/api/agent/chat', {
        'sequent_id': sequentId,
        'state_id': stateId,
        'message': message,
        'prompt_name': ?promptName,
        'previous_interaction_id': ?previousInteractionId,
        'deep': deep,
      });
}
