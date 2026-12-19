---- MODULE trailing_indented_closing ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
I == INSTANCE Lib
Inv == I!V = 1
====
---- MODULE Lib ----
(*
  ======== section ========
*)
V == 1
====
