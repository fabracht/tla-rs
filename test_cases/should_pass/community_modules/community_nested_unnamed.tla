---- MODULE community_nested_unnamed ----
EXTENDS Naturals
---- MODULE SequencesExt ----
Reverse(s) == "nestedrev"
====
INSTANCE SequencesExt
VARIABLE x
Init == x = Reverse(<<1, 2>>)
Next == UNCHANGED x
Inv == x = "nestedrev"
====
