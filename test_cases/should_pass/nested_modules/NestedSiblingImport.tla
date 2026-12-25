---- MODULE NestedSiblingImport ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
---- MODULE Holder ----
---- MODULE Given ----
CONSTANT c
D == c
J == INSTANCE NestedLibrary
====
INSTANCE Given WITH c <- 4
---- MODULE Using ----
G == D + J!Ten
====
---- MODULE Importing ----
INSTANCE Using
====
I == INSTANCE Importing
====
K == INSTANCE Holder
D == 0
J == INSTANCE NestedLibraryAgain
Inv == K!I!G = 14 /\ D = 0 /\ J!Ten = 20
====
