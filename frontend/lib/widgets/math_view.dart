import 'dart:math' as math;

import 'package:flutter/material.dart';
import 'package:flutter/services.dart';

/// Selected semantic sub-expression inside a rendered `MathJSON` tree (Option A).
class MathSubexprSelection {
  const MathSubexprSelection({
    required this.path,
    required this.node,
    this.sourceOffsets,
  });

  final List<int> path;
  final dynamic node;
  final List<int>? sourceOffsets;
}

/// Option A: Native Flutter `MathJSON` (`https://cortexjs.io/math-json/`) widget renderer.
///
/// Consumes structured `MathJSON` S-expression trees directly from the backend's single AST
/// with ZERO client-side LaTeX/string parser and ZERO third-party math packages.
/// Every rendered widget node maps 1-to-1 to a semantic `MathJSON` sub-expression,
/// enabling direct sub-term click selection and 100% clean `dart2wasm` compilation.
class MathJsonView extends StatelessWidget {
  const MathJsonView(
    this.mathJson, {
    super.key,
    this.fontSize = 14.5,
    this.color = const Color(0xFFF8FAFC),
    this.copyText,
    this.selectedPath,
    this.onSelectSubexpr,
  });

  final dynamic mathJson;
  final double fontSize;
  final Color color;
  final String? copyText;
  final List<int>? selectedPath;
  final ValueChanged<MathSubexprSelection>? onSelectSubexpr;

  @override
  Widget build(BuildContext context) {
    final content = SingleChildScrollView(
      scrollDirection: Axis.horizontal,
      child: _buildNode(
        mathJson,
        size: fontSize,
        color: color,
        parentPrec: 0,
        path: const <int>[],
        selectedPath: selectedPath,
        onSelect: onSelectSubexpr,
      ),
    );
    if (copyText == null || copyText!.isEmpty) return content;
    return GestureDetector(
      onLongPress: () => Clipboard.setData(ClipboardData(text: copyText!)),
      child: content,
    );
  }
}

({dynamic core, List<int>? spans}) _unwrapNode(dynamic node) {
  if (node is Map) {
    List<int>? spans;
    final rawOffsets = node['sourceOffsets'];
    if (rawOffsets is List && rawOffsets.length >= 2) {
      spans = [(rawOffsets[0] as num).toInt(), (rawOffsets[1] as num).toInt()];
    }
    if (node.containsKey('fn')) return (core: node['fn'], spans: spans);
    if (node.containsKey('sym')) return (core: node['sym']?.toString() ?? '', spans: spans);
    if (node.containsKey('num')) return (core: node['num']?.toString() ?? '0', spans: spans);
  }
  return (core: node, spans: null);
}

bool _samePath(List<int> a, List<int>? b) {
  if (b == null || a.length != b.length) return false;
  for (var i = 0; i < a.length; i++) {
    if (a[i] != b[i]) return false;
  }
  return true;
}

const _precTable = <String, int>{
  'ForAll': 10,
  'Exists': 10,
  'HasType': 12,
  'Assign': 12,
  'Equivalent': 15,
  'Implies': 20,
  'Or': 30,
  'And': 35,
  'Equal': 40,
  'NotEqual': 40,
  'Less': 40,
  'LessEqual': 40,
  'Greater': 40,
  'GreaterEqual': 40,
  'Divides': 40,
  'Element': 40,
  'Add': 50,
  'Subtract': 50,
  'Multiply': 60,
  'Divide': 60,
  'Rational': 60,
  'Negate': 70,
  'Not': 75,
  'Power': 80,
};

const _constSymbols = <String, String>{
  'NaturalNumbers': 'ℕ',
  'Integers': 'ℤ',
  'Rationals': 'ℚ',
  'RealNumbers': 'ℝ',
  'Booleans': 'Prop',
  'True': '⊤',
  'False': '⊥',
  'Pi': 'π',
  'ExponentialE': 'e',
  'Nothing': '',
};

const _infixGlyphs = <String, String>{
  'Add': '+',
  'Subtract': '−',
  'Multiply': '·',
  'Equal': '=',
  'Assign': '≔',
  'NotEqual': '≠',
  'Less': '<',
  'LessEqual': '≤',
  'Greater': '>',
  'GreaterEqual': '≥',
  'Divides': '∣',
  'Element': '∈',
  'HasType': ':',
  'And': '∧',
  'Or': '∨',
  'Implies': '→',
  'Equivalent': '↔',
};

Widget _atomText(
  String text, {
  required double size,
  required Color color,
  bool italic = false,
  bool bold = false,
  bool isOp = false,
}) {
  if (text.isEmpty) return const SizedBox.shrink();
  return Padding(
    padding: EdgeInsets.symmetric(horizontal: isOp ? 3.2 : 0.6),
    child: Text(
      text,
      style: TextStyle(
        fontFamily: 'Noto Sans Math',
        fontSize: size,
        color: color,
        fontStyle: italic ? FontStyle.italic : FontStyle.normal,
        fontWeight: bold ? FontWeight.w700 : FontWeight.w400,
        height: 1.2,
      ),
    ),
  );
}

Widget _wrapInteractive({
  required Widget child,
  required dynamic rawNode,
  required List<int> path,
  required List<int>? spans,
  required List<int>? selectedPath,
  required ValueChanged<MathSubexprSelection>? onSelect,
}) {
  if (onSelect == null) return child;
  final isSelected = _samePath(path, selectedPath);
  return GestureDetector(
    behavior: HitTestBehavior.opaque,
    onTap: () => onSelect(MathSubexprSelection(path: path, node: rawNode, sourceOffsets: spans)),
    child: Container(
      padding: isSelected ? const EdgeInsets.symmetric(horizontal: 2, vertical: 1) : EdgeInsets.zero,
      decoration: isSelected
          ? BoxDecoration(
              color: const Color(0x3338BDF8),
              borderRadius: BorderRadius.circular(3),
              border: Border.all(color: const Color(0xFF38BDF8), width: 0.8),
            )
          : null,
      child: child,
    ),
  );
}

Widget _maybeParen(Widget inner, bool needParen, double size, Color color) {
  if (!needParen) return inner;
  return Row(
    mainAxisSize: MainAxisSize.min,
    crossAxisAlignment: CrossAxisAlignment.center,
    children: [
      _atomText('(', size: size, color: color.withValues(alpha: 0.8)),
      inner,
      _atomText(')', size: size, color: color.withValues(alpha: 0.8)),
    ],
  );
}

Widget _buildNode(
  dynamic rawNode, {
  required double size,
  required Color color,
  required int parentPrec,
  required List<int> path,
  required List<int>? selectedPath,
  required ValueChanged<MathSubexprSelection>? onSelect,
}) {
  final unwrapped = _unwrapNode(rawNode);
  final core = unwrapped.core;

  if (core == null) return const SizedBox.shrink();

  if (core is num) {
    final s = (core is double && core == core.roundToDouble()) ? core.toInt().toString() : core.toString();
    return _wrapInteractive(
      child: _atomText(s, size: size, color: color),
      rawNode: rawNode,
      path: path,
      spans: unwrapped.spans,
      selectedPath: selectedPath,
      onSelect: onSelect,
    );
  }

  if (core is String) {
    if (_constSymbols.containsKey(core)) {
      final sym = _constSymbols[core]!;
      final isBb = core == 'NaturalNumbers' || core == 'Integers' || core == 'Rationals' || core == 'RealNumbers';
      return _wrapInteractive(
        child: _atomText(sym, size: size, color: color, bold: isBb),
        rawNode: rawNode,
        path: path,
        spans: unwrapped.spans,
        selectedPath: selectedPath,
        onSelect: onSelect,
      );
    }
    final clean = core.replaceFirst('MathWars.', '');
    final isSingleVar = clean.length == 1 && RegExp(r'^[A-Za-z]$').hasMatch(clean);
    return _wrapInteractive(
      child: _atomText(clean, size: size, color: color, italic: isSingleVar),
      rawNode: rawNode,
      path: path,
      spans: unwrapped.spans,
      selectedPath: selectedPath,
      onSelect: onSelect,
    );
  }

  if (core is! List || core.isEmpty) {
    return _atomText(core.toString(), size: size, color: color);
  }

  final head = core.first.toString();
  final args = core.sublist(1);
  final prec = _precTable[head] ?? 90;
  final needParen = prec < parentPrec;

  Widget built;

  if ((head == 'Divide' || head == 'Rational') && args.length == 2) {
    final subSize = (size * 0.82).clamp(10.0, size);
    built = Padding(
      padding: const EdgeInsets.symmetric(horizontal: 3),
      child: IntrinsicWidth(
        child: Column(
          mainAxisSize: MainAxisSize.min,
          children: [
            _buildNode(args[0], size: subSize, color: color, parentPrec: 0, path: [...path, 1], selectedPath: selectedPath, onSelect: onSelect),
            Container(
              height: 1.1,
              color: color.withValues(alpha: 0.85),
              margin: const EdgeInsets.symmetric(vertical: 1.5),
            ),
            _buildNode(args[1], size: subSize, color: color, parentPrec: 0, path: [...path, 2], selectedPath: selectedPath, onSelect: onSelect),
          ],
        ),
      ),
    );
  } else if (head == 'Sqrt' && args.length == 1) {
    built = Row(
      mainAxisSize: MainAxisSize.min,
      crossAxisAlignment: CrossAxisAlignment.center,
      children: [
        _atomText('√', size: size * 1.12, color: color),
        Container(
          decoration: BoxDecoration(
            border: Border(top: BorderSide(color: color.withValues(alpha: 0.85), width: 1.1)),
          ),
          padding: const EdgeInsets.only(top: 1, left: 2, right: 2),
          child: _buildNode(args[0], size: size * 0.94, color: color, parentPrec: 0, path: [...path, 1], selectedPath: selectedPath, onSelect: onSelect),
        ),
      ],
    );
  } else if (head == 'Power' && args.length == 2) {
    final scriptSize = (size * 0.72).clamp(9.0, size);
    built = Row(
      mainAxisSize: MainAxisSize.min,
      crossAxisAlignment: CrossAxisAlignment.center,
      children: [
        _buildNode(args[0], size: size, color: color, parentPrec: prec, path: [...path, 1], selectedPath: selectedPath, onSelect: onSelect),
        Transform.translate(
          offset: Offset(0, -size * 0.24),
          child: _buildNode(args[1], size: scriptSize, color: color, parentPrec: 0, path: [...path, 2], selectedPath: selectedPath, onSelect: onSelect),
        ),
      ],
    );
  } else if (head == 'Subscript' && args.length == 2) {
    final scriptSize = (size * 0.72).clamp(9.0, size);
    built = Row(
      mainAxisSize: MainAxisSize.min,
      crossAxisAlignment: CrossAxisAlignment.center,
      children: [
        _buildNode(args[0], size: size, color: color, parentPrec: 90, path: [...path, 1], selectedPath: selectedPath, onSelect: onSelect),
        Transform.translate(
          offset: Offset(0, size * 0.18),
          child: _buildNode(args[1], size: scriptSize, color: color, parentPrec: 0, path: [...path, 2], selectedPath: selectedPath, onSelect: onSelect),
        ),
      ],
    );
  } else if (head == 'Negate' && args.length == 1) {
    built = _maybeParen(
      Row(
        mainAxisSize: MainAxisSize.min,
        children: [
          _atomText('−', size: size, color: color),
          _buildNode(args[0], size: size, color: color, parentPrec: prec, path: [...path, 1], selectedPath: selectedPath, onSelect: onSelect),
        ],
      ),
      needParen,
      size,
      color,
    );
  } else if (head == 'Not' && args.length == 1) {
    built = _maybeParen(
      Row(
        mainAxisSize: MainAxisSize.min,
        children: [
          _atomText('¬', size: size, color: color),
          _buildNode(args[0], size: size, color: color, parentPrec: prec, path: [...path, 1], selectedPath: selectedPath, onSelect: onSelect),
        ],
      ),
      needParen,
      size,
      color,
    );
  } else if (head == 'Abs' && args.length == 1) {
    built = Row(
      mainAxisSize: MainAxisSize.min,
      children: [
        _atomText('|', size: size, color: color),
        _buildNode(args[0], size: size, color: color, parentPrec: 0, path: [...path, 1], selectedPath: selectedPath, onSelect: onSelect),
        _atomText('|', size: size, color: color),
      ],
    );
  } else if ((head == 'ForAll' || head == 'Exists') && args.length == 2) {
    final q = head == 'ForAll' ? '∀' : '∃';
    built = _maybeParen(
      Row(
        mainAxisSize: MainAxisSize.min,
        children: [
          _atomText(q, size: size, color: color, isOp: true),
          _buildNode(args[0], size: size, color: color, parentPrec: 0, path: [...path, 1], selectedPath: selectedPath, onSelect: onSelect),
          _atomText(', ', size: size, color: color),
          _buildNode(args[1], size: size, color: color, parentPrec: prec, path: [...path, 2], selectedPath: selectedPath, onSelect: onSelect),
        ],
      ),
      needParen,
      size,
      color,
    );
  } else if (head == 'Tuple' || head == 'List') {
    final open = head == 'Tuple' ? '⟨' : '[';
    final close = head == 'Tuple' ? '⟩' : ']';
    final children = <Widget>[_atomText(open, size: size, color: color)];
    for (var i = 0; i < args.length; i++) {
      if (i > 0) children.add(_atomText(', ', size: size, color: color));
      children.add(
        _buildNode(args[i], size: size, color: color, parentPrec: 0, path: [...path, i + 1], selectedPath: selectedPath, onSelect: onSelect),
      );
    }
    children.add(_atomText(close, size: size, color: color));
    built = Row(mainAxisSize: MainAxisSize.min, children: children);
  } else if (_infixGlyphs.containsKey(head) && args.length >= 2) {
    final glyph = _infixGlyphs[head]!;
    final children = <Widget>[];
    for (var i = 0; i < args.length; i++) {
      if (i > 0) {
        children.add(_atomText(glyph, size: size, color: color, isOp: true));
      }
      final childPrec = (head == 'Subtract' && i > 0) || (head == 'Implies' && i == 0) ? prec + 1 : prec;
      children.add(
        _buildNode(args[i], size: size, color: color, parentPrec: childPrec, path: [...path, i + 1], selectedPath: selectedPath, onSelect: onSelect),
      );
    }
    built = _maybeParen(
      Row(mainAxisSize: MainAxisSize.min, crossAxisAlignment: CrossAxisAlignment.center, children: children),
      needParen,
      size,
      color,
    );
  } else {
    // General function application `f(a, b)`
    final cleanHead = head.replaceFirst('MathWars.', '');
    final children = <Widget>[
      _atomText(cleanHead, size: size, color: color),
      _atomText('(', size: size, color: color.withValues(alpha: 0.75)),
    ];
    for (var i = 0; i < args.length; i++) {
      if (i > 0) children.add(_atomText(', ', size: size, color: color));
      children.add(
        _buildNode(args[i], size: size, color: color, parentPrec: 0, path: [...path, i + 1], selectedPath: selectedPath, onSelect: onSelect),
      );
    }
    children.add(_atomText(')', size: size, color: color.withValues(alpha: 0.75)));
    built = Row(mainAxisSize: MainAxisSize.min, crossAxisAlignment: CrossAxisAlignment.center, children: children);
  }

  return _wrapInteractive(
    child: built,
    rawNode: rawNode,
    path: path,
    spans: unwrapped.spans,
    selectedPath: selectedPath,
    onSelect: onSelect,
  );
}

/// Fast 60fps local numeric evaluator over `MathJSON` trees for Explanaria domain sliders.
/// Zero string parser: walks the JSON array directly in memory.
double? evalMathJsonDouble(dynamic rawNode, Map<String, double> env) {
  final core = _unwrapNode(rawNode).core;
  if (core is num) return core.toDouble();
  if (core is String) {
    if (core == 'Pi') return math.pi;
    if (core == 'ExponentialE') return math.e;
    final asNum = double.tryParse(core);
    if (asNum != null) return asNum;
    return env[core] ?? 1.0;
  }
  if (core is! List || core.isEmpty) return null;
  final head = core.first.toString();
  final args = core.sublist(1);

  switch (head) {
    case 'Add':
      var sum = 0.0;
      for (final a in args) {
        final v = evalMathJsonDouble(a, env);
        if (v == null || !v.isFinite) return null;
        sum += v;
      }
      return sum;
    case 'Subtract':
      if (args.length != 2) return null;
      final a = evalMathJsonDouble(args[0], env);
      final b = evalMathJsonDouble(args[1], env);
      return (a != null && b != null) ? a - b : null;
    case 'Multiply':
      var prod = 1.0;
      for (final a in args) {
        final v = evalMathJsonDouble(a, env);
        if (v == null || !v.isFinite) return null;
        prod *= v;
      }
      return prod;
    case 'Divide':
    case 'Rational':
      if (args.length != 2) return null;
      final a = evalMathJsonDouble(args[0], env);
      final b = evalMathJsonDouble(args[1], env);
      if (a == null || b == null || b.abs() < 1e-12) return null;
      return a / b;
    case 'Negate':
      if (args.length != 1) return null;
      final v = evalMathJsonDouble(args[0], env);
      return v != null ? -v : null;
    case 'Power':
      if (args.length != 2) return null;
      final a = evalMathJsonDouble(args[0], env);
      final b = evalMathJsonDouble(args[1], env);
      if (a == null || b == null) return null;
      final r = math.pow(a, b).toDouble();
      return r.isFinite ? r : null;
    case 'Sqrt':
      if (args.length != 1) return null;
      final v = evalMathJsonDouble(args[0], env);
      return (v != null && v >= 0) ? math.sqrt(v) : null;
    case 'Abs':
      if (args.length != 1) return null;
      final v = evalMathJsonDouble(args[0], env);
      return v?.abs();
    case 'Sin':
      final v = args.isNotEmpty ? evalMathJsonDouble(args[0], env) : null;
      return v != null ? math.sin(v) : null;
    case 'Cos':
      final v = args.isNotEmpty ? evalMathJsonDouble(args[0], env) : null;
      return v != null ? math.cos(v) : null;
    case 'Tan':
      final v = args.isNotEmpty ? evalMathJsonDouble(args[0], env) : null;
      return v != null ? math.tan(v) : null;
    case 'Exp':
      final v = args.isNotEmpty ? evalMathJsonDouble(args[0], env) : null;
      return v != null ? math.exp(v) : null;
    case 'Log':
    case 'Ln':
      final v = args.isNotEmpty ? evalMathJsonDouble(args[0], env) : null;
      return (v != null && v > 0) ? math.log(v) : null;
    case 'MathWars.sumTo':
    case 'sumTo':
      final v = args.isNotEmpty ? evalMathJsonDouble(args[0], env) : null;
      return v != null ? 0.5 * v * (v + 1.0) : null;
    case 'MathWars.sumOdds':
    case 'sumOdds':
      final v = args.isNotEmpty ? evalMathJsonDouble(args[0], env) : null;
      return v != null ? v * v : null;
    case 'MathWars.eulerPoly':
    case 'eulerPoly':
      final v = args.isNotEmpty ? evalMathJsonDouble(args[0], env) : null;
      return v != null ? v * v + v + 41.0 : null;
    default:
      return null;
  }
}

/// Compact plain-text projection of a `MathJSON` sub-expression for clipboard / REPL insertion.
String mathJsonToPlainText(dynamic rawNode) {
  final core = _unwrapNode(rawNode).core;
  if (core == null) return '';
  if (core is num) return core.toString();
  if (core is String) return _constSymbols[core] ?? core.replaceFirst('MathWars.', '');
  if (core is! List || core.isEmpty) return core.toString();
  final head = core.first.toString();
  final args = core.sublist(1);
  if (head == 'Power' && args.length == 2) {
    return '(${mathJsonToPlainText(args[0])})^(${mathJsonToPlainText(args[1])})';
  }
  if ((head == 'Divide' || head == 'Rational') && args.length == 2) {
    return '(${mathJsonToPlainText(args[0])})/(${mathJsonToPlainText(args[1])})';
  }
  if (head == 'Negate' && args.length == 1) return '-${mathJsonToPlainText(args[0])}';
  if (head == 'Not' && args.length == 1) return '¬(${mathJsonToPlainText(args[0])})';
  if (_infixGlyphs.containsKey(head) && args.length >= 2) {
    final op = head == 'Multiply' ? '*' : (head == 'Subtract' ? '-' : _infixGlyphs[head]!);
    return args.map(mathJsonToPlainText).join(' $op ');
  }
  return '$head(${args.map(mathJsonToPlainText).join(', ')})';
}
