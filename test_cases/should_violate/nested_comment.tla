---- MODULE nested_comment ----
EXTENDS Naturals
VARIABLE x
(* outer (* inner *) still comment
   ====
   still comment *)
Init == x = 0
Next == x' = 1 - x
InvSmall == x < 1
====
