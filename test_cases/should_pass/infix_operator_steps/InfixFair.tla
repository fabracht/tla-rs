---- MODULE InfixFair ----
EXTENDS Integers
VARIABLE x
a ** b == a < b /\ x' = b
a \oplus b == a /\ b
Init == x = 0
Next == (x ** 1) \oplus (x < 5) \/ x ** 2 \/ (x = 2 /\ x' = 0)
Spec == Init /\ [][Next]_x /\ SF_x((x ** 2) \oplus (x < 3))
P == []<>(x = 2)
====
