---- MODULE trailing_in_comment ----
EXTENDS Naturals
VARIABLE x
(*
---- MODULE Fake ----
F == 1
====
*)
A == INSTANCE Fake
Init == x = 0
Next == x' = 1 - x
Inv == A!F = 1
====
