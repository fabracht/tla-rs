---- MODULE value_override_visible ----
EXTENDS Naturals, VOVisible, VOHidden
VARIABLE x
Init == x = VisibleVal
Next == x' = x
Inv == x = 2
====
