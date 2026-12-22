---- MODULE trailing_commented_between ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE Lib
Init == x = 0
Next == x' = 1 - x
Inv == I!V = 2
====
(*
---- MODULE Lib ----
V == 1
====
*)
---- MODULE Lib ----
V == 2
====
