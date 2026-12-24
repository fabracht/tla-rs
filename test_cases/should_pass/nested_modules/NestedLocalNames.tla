---- MODULE NestedLocalNames ----
EXTENDS Naturals, NestedLocalNamesLibrary, Extended
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Ten == 0
J == INSTANCE NestedLibraryAgain
LocalD == 1
I == INSTANCE Instanced
Inv ==
  /\ InExtended = 10
  /\ I!Use = 30
  /\ ThroughJ = 10
  /\ J!Ten = 20
  /\ Ten = 0
====
