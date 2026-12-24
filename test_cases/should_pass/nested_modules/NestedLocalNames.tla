---- MODULE NestedLocalNames ----
EXTENDS Naturals, NestedLocalNamesLibrary, Extended
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Ten == 0
I == INSTANCE Instanced
Inv ==
  /\ InExtended = 10
  /\ I!Use = 30
  /\ ThroughJ = 10
  /\ Ten = 0
====
