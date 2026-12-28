EXTENDS Naturals

VARIABLES x

Init == x \in 0..5

Next == x < 10 /\ x' = x + 1 /\ x' \in Nat

Inv == x <= 10
