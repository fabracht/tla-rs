---- MODULE infix_operator_parameter ----
EXTENDS Naturals, InfixParamLib
VARIABLE x
a \ominus b == a * 10 + b
Apply(_ \oplus _, u, v) == u \oplus v
Both(_ \oplus _, u, v) == <<u \oplus v, u \ominus v>>
Twice(_ \oplus _, u) == u \oplus u
Outer(Op(_, _), u) == Twice(Op, u)
Min(_ \prec _, u, v) == IF u \prec v THEN u ELSE v
Pick(c, _ \otimes _, u) == IF c THEN u \otimes u ELSE u
Plus(a, b) == a + b
Times(a, b) == a * b
Less(a, b) == a < b
Star(_ ** _, u, v) == u ** v
Maps(_ :> _, u, v) == u :> v
RECURSIVE R(_, _, _)
R(_ \oplus _, n, acc) == IF n = 0 THEN acc ELSE R(Plus, n - 1, acc \oplus n)
Init == x = 0
Next == x' = Apply(Plus, x, 1) % 3
Inv ==
    /\ Apply(Plus, 1, 2) = 3
    /\ Apply(Times, x, 4) = 4 * x
    /\ Both(Plus, 1, 2) = <<3, 12>>
    /\ Outer(Times, 3) = 9
    /\ Min(Less, 5, x) = x
    /\ Pick(TRUE, Plus, x) = 2 * x
    /\ Apply(LAMBDA a, b : a - b, 5, 3) = 2
    /\ Combine(Times, x, 3) = 3 * x
    /\ Star(Times, x, 5) = 5 * x
    /\ Maps(Plus, x, 5) = x + 5
    /\ R(Times, 2, 2) = 5
====
