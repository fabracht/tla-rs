---- MODULE InfixStepOperand ----
EXTENDS Integers
VARIABLES x, y

a ** b == a' = b
Near(v, w) == \E t \in 0..1 : v ** (w + t)
a ## b == \E t \in 1..2 : x' = a + t + b

Init == x = 0 /\ y = 0
Next ==
    /\ x' \in 0..3
    /\ LET t[n \in 0..2] == x
           q[n \in 0..2] == IF n = 0 THEN t[1] ELSE q[n - 1]
       IN \/ y' = 1 /\ Near(x, q[1])
          \/ y' = 2 /\ q[1] ## 0
====
