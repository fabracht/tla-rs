---- MODULE NestedOwnImports ----
EXTENDS Naturals, NestedOwnImportsMiddle
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
---- MODULE Extending ----
EXTENDS NestedLibrary
E == Ten
====
---- MODULE Instancing ----
INSTANCE NestedLibrary
G == Ten + 1
====
---- MODULE Outer ----
---- MODULE Inner ----
INSTANCE NestedLibrary
H == Ten + 2
====
I == INSTANCE Inner
Reach == I!H
====
---- MODULE Shown ----
EXTENDS NestedLibrary
ShownTen == Ten
====
INSTANCE NestedLibrary
INSTANCE Shown
A == INSTANCE Extending
B == INSTANCE Instancing
C == INSTANCE Outer
Inv == Ten = 10 /\ A!E = 10 /\ B!G = 11 /\ C!Reach = 12 /\ ShownTen = 10 /\ InMiddle = 13
====
