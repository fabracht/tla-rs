---- MODULE recursive_infix_action ----
EXTENDS Naturals
VARIABLE x
RECURSIVE _ \ominus _
a \ominus b == IF b = 0 THEN x' = a ELSE LET inc(q) == q + 1 IN inc(a) \ominus (b - 1)
Init == x = 0
Next == x < 3 /\ x \ominus 1
InvEnabled == x < 3 => ENABLED (x \ominus 2)
====
