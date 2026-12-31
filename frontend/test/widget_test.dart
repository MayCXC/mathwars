import 'package:flutter/material.dart';
import 'package:flutter_test/flutter_test.dart';
import 'package:mathwars_web/models/models.dart';
import 'package:mathwars_web/widgets/math_view.dart';

void main() {
  test('leanExprToLatex translates logic and algebra operators cleanly', () {
    expect(leanExprToLatex('P → Q'), contains(r'\to'));
    expect(leanExprToLatex('∀ a b : Int, 2 * a * b ≤ a^2 + b^2'), contains(r'\mathbb{Z}'));
    expect(leanExprToLatex('∀ a b : Int, 2 * a * b ≤ a^2 + b^2'), contains(r'\le'));
  });

  test('FitchScope roundtrips cleanly through JSON', () {
    final scope = FitchScope(
      id: 's0',
      kind: 'root',
      assumptions: [FitchLine(id: 'p0', label: 'h', formula: 'P → Q', rule: 'Premise', kind: 'premise')],
      items: [
        FitchScope(
          id: 's1',
          kind: 'subproof',
          assumptions: [FitchLine(id: 'a0', label: 'hp', formula: 'P', rule: 'Assume', kind: 'assumption')],
          items: [FitchLine(id: 'l0', formula: 'Q', rule: '→E', refs: ['h', 'hp'], kind: 'goal')],
        ),
      ],
    );
    final rt = FitchScope.fromJson(scope.toJson());
    expect(rt.assumptions.length, 1);
    expect(rt.items.length, 1);
    expect(rt.items.first, isA<FitchScope>());
  });

  testWidgets('MathView renders fractions, exponents, and quantifiers cleanly', (tester) async {
    await tester.pumpWidget(
      const MaterialApp(
        home: Scaffold(
          body: MathView(r'\forall x \in \mathbb{Z}, \frac{x^{2} + 1}{2} \ge \sqrt{x}'),
        ),
      ),
    );
    expect(find.text('∀'), findsOneWidget);
    expect(find.text('ℤ'), findsOneWidget);
    expect(find.text('√'), findsOneWidget);
  });
}
