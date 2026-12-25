---- MODULE LetActionName ----
EXTENDS StepOperators
VARIABLE x
a ** b == a' = b

Named(p) == LET q == p IN x = 0 /\ Set(q, 1)
Infix(p) == LET q == p IN x = 1 /\ q ** 2
Plain == LET q == x IN x = 2 /\ Set(q, 3)

Init == x = 0
Next == Named(x) \/ Infix(x) \/ Plain
Inv == x < 3
====
