import 'dart:async';

import 'package:cloud_firestore/cloud_firestore.dart';
import 'package:firebase_core/firebase_core.dart';
import 'package:flutter/material.dart';

import '../models/models.dart';
import 'api_client.dart';

/// Immutable snapshot modeled on `FirebaseUI-Flutter`'s `FirestoreQueryBuilderSnapshot`
/// (`packages/firebase_ui_firestore/lib/src/query_builder.dart`):
/// retains previously loaded `nodes` across query transitions, local-cache warmups,
/// and transient errors so the Proof-DAG workbench never flickers or drops state.
class ProofDagSnapshot {
  const ProofDagSnapshot({
    required this.nodes,
    required this.isFetching,
    required this.hasData,
    required this.hasError,
    this.error,
  });

  const ProofDagSnapshot.initial()
      : nodes = const [],
        isFetching = true,
        hasData = false,
        hasError = false,
        error = null;

  final List<ProofNodeModel> nodes;
  final bool isFetching;
  final bool hasData;
  final bool hasError;
  final Object? error;

  ProofDagSnapshot copyWith({
    List<ProofNodeModel>? nodes,
    bool? isFetching,
    bool? hasData,
    bool? hasError,
    Object? error,
    bool clearError = false,
  }) =>
      ProofDagSnapshot(
        nodes: nodes ?? this.nodes,
        isFetching: isFetching ?? this.isFetching,
        hasData: hasData ?? this.hasData,
        hasError: hasError ?? this.hasError,
        error: clearError ? null : (error ?? this.error),
      );
}

/// Shared local/Firestore Proof-DAG coordinator grounded on `FirebaseUI-Flutter`'s
/// `FirestoreQueryBuilder` implementation idioms (`withConverter`, explicit
/// `StreamSubscription` lifecycle, cache-shrink guard, and `docChanges.isEmpty` filter).
class ProofDagStreamService {
  ProofDagStreamService({required this.api});

  final MathWarsApiClient api;
  final Map<String, StreamController<List<ProofNodeModel>>> _localControllers = {};
  bool _firebaseChecked = false;
  bool _firebaseActive = false;

  static const _fbApiKey = String.fromEnvironment('FIREBASE_API_KEY');
  static const _fbProjectId = String.fromEnvironment('FIREBASE_PROJECT_ID');
  static const _fbAppId = String.fromEnvironment('FIREBASE_APP_ID');
  static const _fbPrefix = String.fromEnvironment('MATHWARS_FIRESTORE_PREFIX', defaultValue: 'mathwars_');

  Future<bool> _ensureFirebase() async {
    if (_firebaseChecked) return _firebaseActive;
    _firebaseChecked = true;
    if (_fbApiKey.isEmpty || _fbProjectId.isEmpty || _fbAppId.isEmpty) {
      return false;
    }
    try {
      if (Firebase.apps.isEmpty) {
        await Firebase.initializeApp(
          options: const FirebaseOptions(
            apiKey: _fbApiKey,
            projectId: _fbProjectId,
            appId: _fbAppId,
            messagingSenderId: String.fromEnvironment('FIREBASE_MESSAGING_SENDER_ID'),
          ),
        );
      }
      _firebaseActive = true;
    } catch (_) {
      _firebaseActive = false;
    }
    return _firebaseActive;
  }

  Query<ProofNodeModel> firestoreDagQuery(String sequentId) {
    return FirebaseFirestore.instance
        .collection('${_fbPrefix}proof_nodes')
        .withConverter<ProofNodeModel>(
          fromFirestore: (snap, _) => ProofNodeModel.fromJson(snap.data() ?? const {}),
          toFirestore: (node, _) => node.toJson(),
        )
        .where('sequent_id', isEqualTo: sequentId);
  }

  Stream<List<ProofNodeModel>> localStream(String sequentId) {
    return _localControllers
        .putIfAbsent(sequentId, () => StreamController<List<ProofNodeModel>>.broadcast())
        .stream;
  }

  Future<bool> ensureFirebase() => _ensureFirebase();

  void publishLocalNodes(String sequentId, List<ProofNodeModel> nodes) {
    final ctrl = _localControllers[sequentId];
    if (ctrl != null && !ctrl.isClosed) {
      ctrl.add(nodes);
    }
  }

  void dispose() {
    for (final c in _localControllers.values) {
      c.close();
    }
    _localControllers.clear();
  }
}

typedef ProofDagWidgetBuilder = Widget Function(BuildContext context, ProofDagSnapshot snapshot);

class ProofDagQueryBuilder extends StatefulWidget {
  const ProofDagQueryBuilder({
    super.key,
    required this.service,
    required this.sequentId,
    required this.builder,
  });

  final ProofDagStreamService service;
  final String sequentId;
  final ProofDagWidgetBuilder builder;

  @override
  State<ProofDagQueryBuilder> createState() => _ProofDagQueryBuilderState();
}

class _ProofDagQueryBuilderState extends State<ProofDagQueryBuilder> {
  StreamSubscription<dynamic>? _subscription;
  ProofDagSnapshot _snapshot = const ProofDagSnapshot.initial();
  int _generation = 0;

  @override
  void initState() {
    super.initState();
    _listen();
  }

  @override
  void didUpdateWidget(covariant ProofDagQueryBuilder oldWidget) {
    super.didUpdateWidget(oldWidget);
    if (oldWidget.sequentId != widget.sequentId) {
      _snapshot = const ProofDagSnapshot.initial();
      _listen();
    }
  }

  Future<void> _listen() async {
    await _subscription?.cancel();
    _subscription = null;
    final gen = ++_generation;
    if (widget.sequentId.isEmpty) return;

    if (mounted) {
      setState(() => _snapshot = _snapshot.copyWith(isFetching: true));
    }

    final useFirestore = await widget.service.ensureFirebase();
    if (!mounted || gen != _generation) return;

    if (useFirestore) {
      try {
        await widget.service.api.getSequentDag(widget.sequentId);
      } catch (_) {}
      if (!mounted || gen != _generation) return;

      var awaitingServer = true;
      var hasRendered = false;

      _subscription = widget.service
          .firestoreDagQuery(widget.sequentId)
          .snapshots(includeMetadataChanges: true)
          .listen(
        (event) {
          if (!mounted || gen != _generation) return;
          if (awaitingServer) {
            if (event.metadata.isFromCache && event.size < _snapshot.nodes.length) {
              return;
            }
            awaitingServer = false;
          }
          if (hasRendered && event.docChanges.isEmpty) {
            return;
          }
          hasRendered = true;
          final list = event.docs.map((d) => d.data()).toList();
          setState(() {
            _snapshot = _snapshot.copyWith(
              nodes: list,
              isFetching: false,
              hasData: true,
              hasError: false,
              clearError: true,
            );
          });
        },
        onError: (Object err, StackTrace _) {
          if (!mounted || gen != _generation) return;
          setState(() {
            _snapshot = _snapshot.copyWith(isFetching: false, hasError: true, error: err);
          });
        },
      );
      return;
    }

    _subscription = widget.service.localStream(widget.sequentId).listen(
      (nodes) {
        if (!mounted || gen != _generation) return;
        setState(() {
          _snapshot = _snapshot.copyWith(
            nodes: nodes,
            isFetching: false,
            hasData: true,
            hasError: false,
            clearError: true,
          );
        });
      },
      onError: (Object err, StackTrace _) {
        if (!mounted || gen != _generation) return;
        setState(() {
          _snapshot = _snapshot.copyWith(isFetching: false, hasError: true, error: err);
        });
      },
    );

    try {
      final initial = await widget.service.api.getSequentDag(widget.sequentId);
      if (!mounted || gen != _generation) return;
      setState(() {
        _snapshot = _snapshot.copyWith(
          nodes: initial,
          isFetching: false,
          hasData: true,
          hasError: false,
          clearError: true,
        );
      });
    } catch (err) {
      if (!mounted || gen != _generation) return;
      setState(() {
        _snapshot = _snapshot.copyWith(isFetching: false, hasError: true, error: err);
      });
    }
  }

  @override
  void dispose() {
    _subscription?.cancel();
    super.dispose();
  }

  @override
  Widget build(BuildContext context) => widget.builder(context, _snapshot);
}
