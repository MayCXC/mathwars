import 'package:flutter/material.dart';
import 'package:flutter/services.dart';

/// Pure-Flutter structured LaTeX / Fitch math renderer (zero third-party math deps,
/// 100% compatible with Flutter Web `dart2wasm` and `dart2js`).
///
/// Parses and renders fractions (`\frac{a}{b}`), superscripts (`x^{2}`), subscripts
/// (`a_{i}`), square roots (`\sqrt{x}`), `\text{...}`, `\mathbb{N|Z|Q|R}`, big
/// operators (`\sum`, `\prod`), and all Fitch logic & algebra symbols.
class MathView extends StatelessWidget {
  const MathView(
    this.latex, {
    super.key,
    this.fontSize = 14.5,
    this.color = const Color(0xFFF8FAFC),
    this.copyable = false,
  });

  final String latex;
  final double fontSize;
  final Color color;
  final bool copyable;

  @override
  Widget build(BuildContext context) {
    final nodes = _parseMath(latex);
    final widget = SingleChildScrollView(
      scrollDirection: Axis.horizontal,
      child: Row(
        mainAxisSize: MainAxisSize.min,
        crossAxisAlignment: CrossAxisAlignment.center,
        children: nodes.map((n) => _renderNode(n, fontSize, color)).toList(),
      ),
    );
    if (!copyable) return widget;
    return GestureDetector(
      onLongPress: () => Clipboard.setData(ClipboardData(text: latex)),
      child: widget,
    );
  }
}

sealed class _MNode {}

class _MText extends _MNode {
  _MText(this.text, {this.italic = false, this.bold = false, this.isOp = false});
  final String text;
  final bool italic;
  final bool bold;
  final bool isOp;
}

class _MGroup extends _MNode {
  _MGroup(this.children);
  final List<_MNode> children;
}

class _MFrac extends _MNode {
  _MFrac(this.num, this.den);
  final _MNode num;
  final _MNode den;
}

class _MSqrt extends _MNode {
  _MSqrt(this.inner);
  final _MNode inner;
}

class _MScript extends _MNode {
  _MScript(this.base, {this.sup, this.sub});
  final _MNode base;
  final _MNode? sup;
  final _MNode? sub;
}

const _cmdSymbols = <String, String>{
  'forall': '∀',
  'exists': '∃',
  'to': '→',
  'rightarrow': '→',
  'implies': '⇒',
  'leftrightarrow': '↔',
  'iff': '⇔',
  'land': '∧',
  'wedge': '∧',
  'lor': '∨',
  'vee': '∨',
  'neg': '¬',
  'lnot': '¬',
  'le': '≤',
  'leq': '≤',
  'ge': '≥',
  'geq': '≥',
  'ne': '≠',
  'neq': '≠',
  'mid': '∣',
  'cdot': '·',
  'times': '×',
  'pm': '±',
  'bot': '⊥',
  'top': '⊤',
  'vdash': '⊢',
  'in': '∈',
  'notin': '∉',
  'subseteq': '⊆',
  'subset': '⊂',
  'cup': '∪',
  'cap': '∩',
  'emptyset': '∅',
  'infty': '∞',
  'pi': 'π',
  'alpha': 'α',
  'beta': 'β',
  'gamma': 'γ',
  'delta': 'δ',
  'Delta': 'Δ',
  'lambda': 'λ',
  'theta': 'θ',
  'sigma': 'σ',
  'tau': 'τ',
  'phi': 'φ',
  'omega': 'ω',
  'sum': '∑',
  'prod': '∏',
  'int': '∫',
  'langle': '⟨',
  'rangle': '⟩',
  'ldots': '…',
  'dots': '…',
  ';': ' ',
  ',': ' ',
  ' ': ' ',
};

const _bbMap = <String, String>{
  'N': 'ℕ',
  'Z': 'ℤ',
  'Q': 'ℚ',
  'R': 'ℝ',
  'C': 'ℂ',
  'P': 'ℙ',
};

const _opSet = <String>{'=', '+', '-', '<', '>', '→', '↔', '⇒', '⇔', '∧', '∨', '≤', '≥', '≠', '∣', '·', '×', '±', '∈', '⊆'};

class _Parser {
  _Parser(this.src);
  final String src;
  int pos = 0;

  bool get done => pos >= src.length;

  List<_MNode> parseSeq({String? stopChar}) {
    final out = <_MNode>[];
    while (!done) {
      if (stopChar != null && src[pos] == stopChar) {
        pos++;
        break;
      }
      final ch = src[pos];
      if (ch == ' ' || ch == '\t' || ch == '\n') {
        pos++;
        continue;
      }
      if (ch == '^' || ch == '_') {
        final isSup = ch == '^';
        pos++;
        final arg = parseAtom();
        if (out.isNotEmpty) {
          final prev = out.removeLast();
          if (prev is _MScript) {
            out.add(_MScript(
              prev.base,
              sup: isSup ? arg : prev.sup,
              sub: isSup ? prev.sub : arg,
            ));
          } else {
            out.add(_MScript(prev, sup: isSup ? arg : null, sub: isSup ? null : arg));
          }
        } else {
          out.add(_MScript(_MText(''), sup: isSup ? arg : null, sub: isSup ? null : arg));
        }
        continue;
      }
      out.add(parseAtom());
    }
    return out;
  }

  _MNode parseAtom() {
    while (!done && src[pos] == ' ') {
      pos++;
    }
    if (done) return _MText('');
    final ch = src[pos];
    if (ch == '{') {
      pos++;
      return _MGroup(parseSeq(stopChar: '}'));
    }
    if (ch == r'\') {
      return parseCommand();
    }
    pos++;
    if (_opSet.contains(ch)) {
      return _MText(ch, isOp: true);
    }
    if (RegExp(r'[A-Za-z]').hasMatch(ch)) {
      // Collect multi-letter identifiers like `sumTo`, `eulerPoly`
      final start = pos - 1;
      while (!done && RegExp(r'[A-Za-z0-9_]').hasMatch(src[pos])) {
        pos++;
      }
      final word = src.substring(start, pos);
      return _MText(word, italic: word.length == 1);
    }
    if (RegExp(r'[0-9]').hasMatch(ch)) {
      final start = pos - 1;
      while (!done && RegExp(r'[0-9.]').hasMatch(src[pos])) {
        pos++;
      }
      return _MText(src.substring(start, pos));
    }
    return _MText(ch);
  }

  String _readRawBraceGroup() {
    while (!done && src[pos] == ' ') {
      pos++;
    }
    if (done) return '';
    if (src[pos] != '{') {
      return src[pos++];
    }
    pos++;
    final buf = StringBuffer();
    var depth = 1;
    while (!done && depth > 0) {
      final c = src[pos++];
      if (c == '{') {
        depth++;
        buf.write(c);
      } else if (c == '}') {
        depth--;
        if (depth > 0) buf.write(c);
      } else {
        buf.write(c);
      }
    }
    return buf.toString();
  }

  _MNode parseCommand() {
    pos++; // skip '\'
    if (done) return _MText('');
    if (!RegExp(r'[A-Za-z]').hasMatch(src[pos])) {
      final sym = src[pos++];
      return _MText(_cmdSymbols[sym] ?? sym);
    }
    final start = pos;
    while (!done && RegExp(r'[A-Za-z]').hasMatch(src[pos])) {
      pos++;
    }
    final cmd = src.substring(start, pos);
    if (cmd == 'frac') {
      final a = parseAtom();
      final b = parseAtom();
      return _MFrac(a, b);
    }
    if (cmd == 'sqrt') {
      return _MSqrt(parseAtom());
    }
    if (cmd == 'text' || cmd == 'mathrm' || cmd == 'operatorname') {
      final txt = _readRawBraceGroup();
      return _MText(txt);
    }
    if (cmd == 'mathbb') {
      final ch = _readRawBraceGroup().trim();
      return _MText(_bbMap[ch] ?? ch, bold: true);
    }
    if (cmd == 'left' || cmd == 'right') {
      while (!done && src[pos] == ' ') {
        pos++;
      }
      if (!done) {
        final delim = src[pos++];
        return _MText(delim == '.' ? '' : delim);
      }
      return _MText('');
    }
    final mapped = _cmdSymbols[cmd];
    if (mapped != null) {
      return _MText(mapped, isOp: _opSet.contains(mapped));
    }
    return _MText(cmd);
  }
}

List<_MNode> _parseMath(String latex) => _Parser(latex).parseSeq();

Widget _renderNode(_MNode node, double size, Color color) {
  switch (node) {
    case _MText t:
      if (t.text.isEmpty) return const SizedBox.shrink();
      return Padding(
        padding: EdgeInsets.symmetric(horizontal: t.isOp ? 3.0 : 0.6),
        child: Text(
          t.text,
          style: TextStyle(
            fontSize: size,
            color: color,
            fontStyle: t.italic ? FontStyle.italic : FontStyle.normal,
            fontWeight: t.bold ? FontWeight.w700 : FontWeight.w400,
            height: 1.2,
          ),
        ),
      );
    case _MGroup g:
      return Row(
        mainAxisSize: MainAxisSize.min,
        crossAxisAlignment: CrossAxisAlignment.center,
        children: g.children.map((c) => _renderNode(c, size, color)).toList(),
      );
    case _MFrac f:
      final subSize = (size * 0.82).clamp(10.0, size);
      return Padding(
        padding: const EdgeInsets.symmetric(horizontal: 3),
        child: IntrinsicWidth(
          child: Column(
            mainAxisSize: MainAxisSize.min,
            children: [
              _renderNode(f.num, subSize, color),
              Container(height: 1.1, color: color.withValues(alpha: 0.85), margin: const EdgeInsets.symmetric(vertical: 1.5)),
              _renderNode(f.den, subSize, color),
            ],
          ),
        ),
      );
    case _MSqrt s:
      return Row(
        mainAxisSize: MainAxisSize.min,
        crossAxisAlignment: CrossAxisAlignment.center,
        children: [
          Text('√', style: TextStyle(fontSize: size * 1.15, color: color)),
          Container(
            decoration: BoxDecoration(
              border: Border(top: BorderSide(color: color.withValues(alpha: 0.85), width: 1.1)),
            ),
            padding: const EdgeInsets.only(top: 1, left: 2, right: 2),
            child: _renderNode(s.inner, size * 0.94, color),
          ),
        ],
      );
    case _MScript sc:
      final scriptSize = (size * 0.72).clamp(9.0, size);
      return Row(
        mainAxisSize: MainAxisSize.min,
        crossAxisAlignment: CrossAxisAlignment.center,
        children: [
          _renderNode(sc.base, size, color),
          Column(
            mainAxisSize: MainAxisSize.min,
            crossAxisAlignment: CrossAxisAlignment.start,
            children: [
              if (sc.sup != null)
                Transform.translate(
                  offset: Offset(0, -size * 0.22),
                  child: _renderNode(sc.sup!, scriptSize, color),
                ),
              if (sc.sub != null)
                Transform.translate(
                  offset: Offset(0, size * 0.16),
                  child: _renderNode(sc.sub!, scriptSize, color),
                ),
            ],
          ),
        ],
      );
  }
}
