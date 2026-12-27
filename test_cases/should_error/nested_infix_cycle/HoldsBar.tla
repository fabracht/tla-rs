---- MODULE HoldsBar ----
INSTANCE HoldsBar
---- MODULE Inner ----
EXTENDS ShowsBar
====
K == INSTANCE Inner
====
