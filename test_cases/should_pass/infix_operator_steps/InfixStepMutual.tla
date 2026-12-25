---- MODULE InfixStepMutual ----
EXTENDS Integers
VARIABLE x

a ** b == a' = b

Init == x = 0
Next ==
    /\ x' \in 0..3
    /\ LET q == x
           RECURSIVE F(_), G(_)
           F(n) == IF n = 0 THEN 9 ELSE G(n - 1)
           G(n) == IF n = 0 THEN q ELSE F(n - 1)
       IN F(1) ** 2
====
