---- MODULE HoldsMany ----
---- MODULE N ----
---- MODULE Q ----
INSTANCE ExtendsMany
====
K == INSTANCE Q
INSTANCE Q
====
Cy == INSTANCE ExtendsMany
---- MODULE A0 ----
EXTENDS N
====
L0 == LET I == INSTANCE A0 IN I!U!1
---- MODULE A1 ----
EXTENDS A0
====
L1 == LET I == INSTANCE A1 IN I!U!1
---- MODULE A2 ----
EXTENDS A1
====
L2 == LET I == INSTANCE A2 IN I!U!1
---- MODULE A3 ----
EXTENDS A2
====
L3 == LET I == INSTANCE A3 IN I!U!1
---- MODULE A4 ----
EXTENDS A3
====
L4 == LET I == INSTANCE A4 IN I!U!1
---- MODULE A5 ----
EXTENDS A4
====
L5 == LET I == INSTANCE A5 IN I!U!1
====
