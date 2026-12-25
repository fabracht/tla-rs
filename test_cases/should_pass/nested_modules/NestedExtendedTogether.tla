---- MODULE NestedExtendedTogether ----
EXTENDS NestedExtendedTogetherMiddle, NestedInLibrary
Init == x = 0
Next == x' = (x + 1) % 3
---- MODULE Extending ----
EXTENDS NestedInLibrary
K == D + 1
====
---- MODULE Deeper ----
EXTENDS NestedInMiddle
Q == D + 2
====
I == INSTANCE Extending
J == INSTANCE Deeper
Inv == D = 6 + x /\ I!K = 7 + x /\ J!Q = 8 + x /\ Both = 6 + x
====
