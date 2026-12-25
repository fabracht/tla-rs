---- MODULE StepRepeatedParameter ----
EXTENDS Naturals
VARIABLES x, y

Set(p, a) == p' = (a + a + a + a + a + a + a + a + a + a) % 3

O1(a) == Set(x, (a + a + a + a + a + a + a + a + a + a + 1) % 3)
O2(a) == O1((a + a + a + a + a + a + a + a + a + a + 1) % 3)
O3(a) == O2((a + a + a + a + a + a + a + a + a + a + 1) % 3)
O4(a) == O3((a + a + a + a + a + a + a + a + a + a + 1) % 3)

Kept(a) == LET next == a' IN next = (a + a + a + a + a + a + a + a + a) % 3 \/ UNCHANGED a
Through(a) == Kept((a + a + a + a + a + a + a + a + a + a) % 3)

Init == x = 0 /\ y = 1
Next == /\ x' \in 0..2
        /\ y' \in 0..2
        /\ O4(x + y)
        /\ Through(x + y)
====
