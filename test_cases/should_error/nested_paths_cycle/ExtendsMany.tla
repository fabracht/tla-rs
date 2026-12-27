---- MODULE ExtendsMany ----
EXTENDS HoldsMany
L1 == LET I == INSTANCE N IN I!V!1
---- MODULE C0 ----
EXTENDS N
====
KC0 == INSTANCE C0
---- MODULE C1 ----
EXTENDS N
====
KC1 == INSTANCE C1
====
