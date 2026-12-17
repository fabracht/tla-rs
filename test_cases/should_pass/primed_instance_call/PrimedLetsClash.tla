---- MODULE PrimedLetsClash ----
VARIABLES x, y
Nested == LET a == x IN LET b == 0 IN a
a == y
====
