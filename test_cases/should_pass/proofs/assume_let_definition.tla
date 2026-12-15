---- MODULE assume_let_definition ----
EXTENDS Naturals
VARIABLE x
THEOREM T == ASSUME NEW c \in Nat, LET a == 1 IN c >= a - 1 PROVE TRUE
Init == x = 0
Next == x' = x
====
