---- MODULE InfixStepRecursiveFunction ----
EXTENDS Naturals
VARIABLES x, y

a ** b == a' = b

Next == /\ x' \in 0..2
        /\ y' \in 0..2
        /\ LET r[s \in 0..2] == IF s = 0 THEN x ELSE r[s - 1] + 1
               q(t) == r[0]
           IN q(0) ** r[1]
Init == x = 0 /\ y = 1
====
