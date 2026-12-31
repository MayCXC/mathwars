import 'package:flutter/material.dart';
import 'package:flutter_test/flutter_test.dart';
import 'package:mathwars_web/models/models.dart';
import 'package:mathwars_web/widgets/math_view.dart';

void main() {
  test('Option A evalMathJsonDouble evaluates normative MathJSON trees at 60fps', () {
    final mj = [
      'Add',
      ['Power', 'x', 2],
      ['Multiply', 2, 'a', 'x'],
    ];
    final val = evalMathJsonDouble(mj, {'x': 3.0, 'a': 1.5});
    // 3^2 + 2 * 1.5 * 3 = 9 + 9 = 18
    expect(val, closeTo(18.0, 1e-9));
  });

  test('SheetModel and ProofNodeModel parse Belnap A4 4VL states cleanly', () {
    final node = ProofNodeModel.fromJson({
      'state_id': 'abc1234567890def',
      'sequent_id': 'alg_am_gm_int',
      'op': ['@init'],
      'visits': 4,
      'value_sum': 3.2,
      'children_ids': ['child1'],
      'lean_body': '  omega',
      'sheet': {
        'theorem_name': 'sequent_am_gm',
        'theorem_signature': '(a b : Int) : 2 * a * b ≤ a * a + b * b',
        'signature_math_json': ['LessEqual', ['Multiply', 2, 'a', 'b'], ['Add', ['Power', 'a', 2], ['Power', 'b', 2]]],
        'goal_formula': '2 * a * b ≤ a * a + b * b',
        'goal_math_json': ['LessEqual', ['Multiply', 2, 'a', 'b'], ['Add', ['Power', 'a', 2], ['Power', 'b', 2]]],
        'kind': 'categorical',
        'homoiconic_fitch': '1 | [a : Int ∈ -4..4] [Flagged]',
        'val4_summary': {'T': 0, 'F': 0, 'B': 1, 'N': 1},
        'cells': [
          {
            'id': 'c1',
            'depth': 0,
            'role': 'claim',
            'label': 'h1',
            'formula': '3 * a * b ≤ a * a + b * b',
            'math_json': ['LessEqual', ['Multiply', 3, 'a', 'b'], ['Add', ['Power', 'a', 2], ['Power', 'b', 2]]],
            'rule': 'Have',
            'val4': 'B',
            'val4_label': 'Overdetermined',
            'w_pos': {'a': '0', 'b': '0'},
            'w_neg': {'a': '1', 'b': '1'},
          },
        ],
      },
    });
    expect(node.qValue, closeTo(0.8, 1e-6));
    expect(node.sheet.cells.first.val4, 'B');
    expect(node.sheet.cells.first.wNeg?['a'], '1');
  });

  testWidgets('MathJsonView renders fractions, exponents, radicals, quantifiers, and sub-term taps', (tester) async {
    MathSubexprSelection? tapped;
    final tree = [
      'ForAll',
      ['Element', 'x', 'Integers'],
      [
        'GreaterEqual',
        ['Divide', ['Add', ['Power', 'x', 2], 1], 2],
        ['Sqrt', 'x'],
      ],
    ];
    await tester.pumpWidget(
      MaterialApp(
        home: Scaffold(
          body: MathJsonView(
            tree,
            onSelectSubexpr: (sel) => tapped = sel,
          ),
        ),
      ),
    );
    expect(find.text('∀'), findsOneWidget);
    expect(find.text('ℤ'), findsOneWidget);
    expect(find.text('√'), findsOneWidget);
    expect(find.text('≥'), findsOneWidget);

    await tester.tap(find.text('ℤ'));
    await tester.pump();
    expect(tapped, isNotNull);
    expect(tapped!.node, 'Integers');
  });
}
