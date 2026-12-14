---- MODULE infix_operator_argument ----
EXTENDS Naturals, Sequences, TLC, InfixArgumentLib
VARIABLE x
a \oplus b == a * 10 + b
Apply(Op(_, _), u, v) == Op(u, v)
ApplyInfix(_ \otimes _, u, v) == u \otimes v
RECURSIVE RSet(_, _, _)
RSet(op(_, _), set, acc) ==
    IF set = {} THEN acc
    ELSE LET s == CHOOSE s \in set : TRUE IN RSet(op, set \ {s}, op(s, acc))
Again(_ \ominus _, u) == ApplyInfix(\ominus, u, u)
RECURSIVE Iter(_, _, _)
Iter(_ \ominus _, n, acc) == IF n = 0 THEN acc ELSE Iter(\ominus, n - 1, acc \ominus n)
Init == x = 0
Next == x' = Apply(+, x, 1) % 3
Inv ==
    /\ Apply(\cup, {1}, {2}) = {1, 2}
    /\ Apply(\intersect, {1, 2}, {2, 3}) = {2}
    /\ Apply(\cap, {1, 2}, {2, 3}) = {2}
    /\ Apply(\, {1, 2}, {2}) = {1}
    /\ Apply(+, 2, 3) = 5
    /\ Apply(-, 5, 3) = 2
    /\ Apply(=, 1, 1)
    /\ Apply(#, 1, 2)
    /\ Apply(<, 1, 2)
    /\ Apply(\leq, 2, 2)
    /\ Apply(\in, 1, {1})
    /\ Apply(\subseteq, {1}, {1, 2})
    /\ Apply(/\, TRUE, TRUE)
    /\ ~Apply(/\, TRUE, FALSE)
    /\ Apply(\/, FALSE, TRUE)
    /\ Apply(=>, FALSE, FALSE)
    /\ Apply(.., 1, 3) = {1, 2, 3}
    /\ Apply(\div, 7, 2) = 3
    /\ Apply(%, 7, 2) = 1
    /\ Apply(\oplus, 1, 2) = 12
    /\ ApplyInfix(+, 2, 3) = 5
    /\ ApplyInfix(\cup, {1}, {2}) = {1, 2}
    /\ RSet(\intersect, {{1, 2}, {2, 3}}, {1, 2, 3}) = {2}
    /\ RSet(\cup, {{1}, {2}}, {}) = {1, 2}
    /\ Lift(\cup, {x}, {5}) = {x, 5}
    /\ LiftInfix(-, 10, x) = 10 - x
    /\ SortSeq(<<3, 1, 2>>, <) = <<1, 2, 3>>
    /\ SortSeq(<<3, 1, 2>>, >) = <<3, 2, 1>>
    /\ Again(+, x) = 2 * x
    /\ Iter(+, 3, 0) = 6
    /\ Iter(-, 2, 10) = 7
====
