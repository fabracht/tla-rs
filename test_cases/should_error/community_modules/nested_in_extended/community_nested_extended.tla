---- MODULE community_nested_extended ----
EXTENDS NestedSequencesExt
VARIABLE x
Init == x = <<Reverse(<<1, 2>>), Front(<<1, 2>>)>>
Next == UNCHANGED x
Inv == x = <<"nestedrev", <<1>>>>
====
