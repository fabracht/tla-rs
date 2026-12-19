---- MODULE assume_print_once ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME PrintT(<<"side">>) /\ \E n \in Nat : n = 3
Init == x = 0
Next == x' = x
====
