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
---- MODULE A1 ----
EXTENDS A0
====
KB == INSTANCE A1
L == LET I == INSTANCE A0 IN I!U!1
====
