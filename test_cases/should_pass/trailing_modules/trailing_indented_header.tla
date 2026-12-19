---- MODULE trailing_indented_header ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
I == INSTANCE Lib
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
