---- MODULE labels_in_expressions ----
EXTENDS Integers

VARIABLE x

Init == start :: x = 0

Next == (inc :: x < 2 /\ x' = x + 1) \/ (stay :: x = 2 /\ UNCHANGED <<x>>)

Spec == Init /\ [][Next]_<<x>>

Double(n) == n + n

Parenthesized == (p :: x) >= 0

CaseArms == CASE x < 0 -> c1 :: FALSE [] OTHER -> c2 :: TRUE

LetParts == LET y == d :: x IN b :: y >= 0

IfParts == IF cond :: x >= 0 THEN t :: TRUE ELSE e :: FALSE

FunctionArgument == <<1>>[i :: 1] = 1

OperatorArgument == Double(arg :: x) = 2 * x

SetElements == {s1 :: x, s2 :: x + 1} = {x, x + 1}

TupleAndRecord == <<tu :: x>>[1] = [f |-> r :: x].f

BoundVariable == \A y \in {0} : q(y) :: x >= y

RightOperand == x >= 0 /\ last :: x <= 2

Inv == Parenthesized /\ CaseArms /\ LetParts /\ IfParts /\ FunctionArgument
       /\ OperatorArgument /\ SetElements /\ TupleAndRecord /\ BoundVariable
       /\ RightOperand
====
