---- MODULE trailing_comment_closing ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE Lib
Init == x = 0
Next == x' = 1 - x
Inv == I!V = 1
====
---- MODULE Lib ----
(* a banner
====
*)
V == 1
====
