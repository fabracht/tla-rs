---- MODULE nested_infix_cycle ----
EXTENDS HoldsBar
---- MODULE Nested ----
====
N == INSTANCE Nested
VARIABLE x
Init == x = 1
Next == UNCHANGED x
====
