---- MODULE subexpression_positional_misuse ----
EXTENDS Naturals
VARIABLE y
c == 2
Pair == /\ c = 1
        /\ c = 2
Arms == CASE c = 1 -> 10 [] OTHER -> 30
Over == [[i \in 1..2 |-> i] EXCEPT ![1] = 5]
Bound == \A b \in 1..2 : b > 0
Param(p) == p + 1
OutOfRange == Pair!3
Zero == Pair!0
OfVariable == y!1
OfLiteral == c!1
OfOther == Arms!2!1
OfExcept == Over!2
NoLabel == Pair!missing
BoundCount == Bound!(1, 2)
NoArguments == Param!1
Deep == CASE c = 1 -> 5 [] c = 2 -> CASE FALSE -> 6 [] TRUE -> 7 [] OTHER -> 8
OfNestedCase == Deep!3!1
Trio == /\ c = 2
        /\ c > 1
        /\ c < 3
ThirdOfTrio == Trio!>>
Valid == Pair!2 /\ Deep!2!2 = 7 /\ Arms!2!2 = 30 /\ Over!1 = <<1, 2>> /\ Bound!(1) /\ Param(1)!1 = 1
Init == y = 0
Next == y' = y
====
