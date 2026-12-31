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

  Future<Map<String, dynamic>> getHealth() => _get('/api/health');

  Future<List<KataModel>> listKatas() async {
    final data = await _get('/api/katas');
    return ((data['katas'] as List?) ?? const [])
        .map((e) => KataModel.fromJson(Map<String, dynamic>.from(e as Map)))
        .toList();
  }

  Future<KataModel> getKata(String kataId) async {
    final data = await _get('/api/katas/$kataId');
    return KataModel.fromJson(data);
  }

  Future<Map<String, dynamic>> syncFitch({
    required String theoremSignature,
    String? leanBody,
    FitchScope? fitchTree,
  }) =>
      _post('/api/fitch/sync', {
        'theorem_signature': theoremSignature,
        'lean_body': ?leanBody,
        if (fitchTree != null) 'fitch_tree': fitchTree.toJson(),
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
    required String kataId,
    String? leanBody,
    FitchScope? fitchTree,
    bool allowSorry = true,
  }) =>
      _post('/api/proof/verify', {
        'kata_id': kataId,
        'lean_body': ?leanBody,
        if (fitchTree != null) 'fitch_tree': fitchTree.toJson(),
        'allow_sorry': allowSorry,
      });

  Future<Map<String, dynamic>> submitProof({
    required String kataId,
    String? leanBody,
    FitchScope? fitchTree,
    String authorLabel = '',
    String commentary = '',
  }) =>
      _post('/api/proof/submit', {
        'kata_id': kataId,
        'lean_body': ?leanBody,
        if (fitchTree != null) 'fitch_tree': fitchTree.toJson(),
        'author_label': authorLabel,
        'commentary': commentary,
        'channel': 'web',
      });

  Future<GalleryResponse> getSolutions({
    required String kataId,
    String axis = 'balanced',
    double mmrLambda = 0.72,
  }) async {
    final data = await _get('/api/katas/$kataId/solutions', {
      'axis': axis,
      'mmr_lambda': mmrLambda.toStringAsFixed(2),
    });
    return GalleryResponse.fromJson(data);
  }

  Future<Map<String, dynamic>> voteSolution({
    required String solutionId,
    required String axis,
    double value = 1.0,
  }) =>
      _post('/api/solutions/$solutionId/vote', {'axis': axis, 'value': value});

  Future<Map<String, dynamic>> compileStep({
    required String kataId,
    required String currentLeanBody,
    required String stepRequest,
    String kernelError = '',
    String? previousInteractionId,
    bool deep = false,
  }) =>
      _post('/api/ai/compile-step', {
        'kata_id': kataId,
        'current_lean_body': currentLeanBody,
        'step_request': stepRequest,
        'kernel_error': kernelError,
        'previous_interaction_id': ?previousInteractionId,
        'deep': deep,
      });

  Future<Map<String, dynamic>> annotateProof({
    required String kataId,
    required String leanBody,
  }) =>
      _post('/api/ai/annotate-proof', {'kata_id': kataId, 'lean_body': leanBody});

  Future<Map<String, dynamic>> generateKata(String topicPrompt) =>
      _post('/api/ai/generate-kata', {'topic_prompt': topicPrompt});
}
