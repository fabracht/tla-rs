---- MODULE LocalInstancePaths ----
EXTENDS Naturals, LocalPathsExtended
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
---- MODULE Importing ----
LOCAL INSTANCE LocalPathsMiddle
InNested == L!Deep!C + 2
====
INSTANCE LocalPathsInstanced
INSTANCE Importing
N == INSTANCE LocalPathsInstanced
L == 5
Inv == InExtended = 7 /\ InInstanced = 8 /\ InNested = 8 /\ N!InInstanced = 8 /\ L = 5
====
