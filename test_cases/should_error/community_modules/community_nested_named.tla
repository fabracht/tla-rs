---- MODULE community_nested_named ----
EXTENDS Naturals
---- MODULE SequencesExt ----
Reverse(s) == "nestedrev"
====
S == INSTANCE SequencesExt
VARIABLE x
Init == x = S!Reverse(<<1, 2>>)
Next == UNCHANGED x
Inv == x = "nestedrev"
====
