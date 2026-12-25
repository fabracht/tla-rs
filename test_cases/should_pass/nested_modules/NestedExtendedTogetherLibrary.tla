---- MODULE NestedExtendedTogetherLibrary ----
EXTENDS Naturals
VARIABLE x
B == 5
---- MODULE NestedInLibrary ----
D == 1 + x + B
====
====
