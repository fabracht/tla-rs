---- MODULE bounded_integers_in_bound ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 100 /\ x' = x + 25
InvInBound == /\ x \in Nat
              /\ -x \in Int
              /\ "a" \notin Nat
              /\ -1 \notin Nat
              /\ -1000 \notin Nat
              /\ ~({-1, 1000} \subseteq Nat)
              /\ 1000 \notin 0..100
====
