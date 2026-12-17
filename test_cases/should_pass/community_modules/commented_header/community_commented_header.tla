---- MODULE community_commented_header ----
EXTENDS Naturals, SequencesExt
(***************************************************************
Example of a nested module:
---- MODULE SequencesExt ----
Reverse(s) == s
====
***************************************************************)
(* ---- MODULE SequencesExt ---- *)
\* ---- MODULE SequencesExt ----
Str == "---- MODULE SequencesExt ----"
VARIABLE x
Init == x = Reverse(<<1, 2>>)
Next == UNCHANGED x
Inv == x = <<2, 1>>
====
