---- MODULE HoldsNested ----
EXTENDS ExtendsHolder
---- MODULE Nested ----
V == 8
====
K == INSTANCE Nested
W == K!V
====
