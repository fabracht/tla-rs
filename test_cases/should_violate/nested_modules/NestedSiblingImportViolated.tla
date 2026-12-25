---- MODULE NestedSiblingImportViolated ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
---- MODULE Holder ----
---- MODULE Given ----
CONSTANT c
D == c
====
INSTANCE Given WITH c <- 4
---- MODULE Using ----
G == D
====
---- MODULE Importing ----
INSTANCE Using
====
I == INSTANCE Importing
====
K == INSTANCE Holder
D == 0
Inv == K!I!G = 0 * x
====
