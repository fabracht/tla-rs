---- MODULE alternating ----
EXTENDS Integers
VARIABLE x
Good == LET f[S \in SUBSET Int] == 500 \in S
        IN ~f[0..100] /\ f[Nat] \in BOOLEAN /\ ~f[0..100]
Init == x = 0
Next == x < 3 /\ Good /\ x' = x + 1
Inv == Good
====
