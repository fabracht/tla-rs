---- MODULE NestedAfterLocalImport ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
---- MODULE Given ----
One == 1
J == INSTANCE NestedLibrary
====
---- MODULE Hiding ----
LOCAL INSTANCE Given
Seen == J!Ten + One
====
INSTANCE Hiding
H == INSTANCE Hiding
---- MODULE Importing ----
INSTANCE Given
E == J!Ten
====
I == INSTANCE Importing
Inv == Seen = 11 /\ H!Seen = 11 /\ I!One = 1 /\ I!J!Ten = 10 /\ I!E = 10
====
