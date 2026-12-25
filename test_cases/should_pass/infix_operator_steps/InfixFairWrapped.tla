---- MODULE InfixFairWrapped ----
EXTENDS Integers
VARIABLES x, y
a ** b == a' = b
Set(a, b) == (a ** b) /\ y' = 0
Init == x = 0 /\ y = 0
Next == Set(x, (x + 1) % 3)
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Set(x, (x + 1) % 3))
Returns == []<>(x = 2)
====
