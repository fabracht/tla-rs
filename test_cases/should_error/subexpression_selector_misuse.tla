---- MODULE subexpression_selector_misuse ----
EXTENDS Naturals
CONSTANT C
VARIABLE x
Y == 1
Op(a) == a + 1
OfVariable == x!:
OfConstant == C!:
OfQuantified == \A b \in 1..2 : b!: = b
OfFiltered == {b \in 1..2 : b!: = 1}
OfMapped == {b!: : b \in 1..2}
OfFunctionBound == [b \in 1..2 |-> b!:]
OfParameter(p) == p!:
NoArguments == Op!:
TooManyArguments == Op(1, 2)!:
ArgumentsOfConstantOperator == Y(1)!:
LetNoArguments == LET L(a) == a IN L!:
LetTooManyArguments == LET L(a) == a IN L(1, 2)!:
Twice == Y!:!:
Selected == Y!: + Op(1)!: + (LET L == 2 IN L!:) = 5
Init == x = 0
Next == x' = x
====
