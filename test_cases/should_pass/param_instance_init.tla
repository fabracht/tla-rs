---- MODULE param_instance_init ----
EXTENDS Naturals

VARIABLE x, y

PI(val) == INSTANCE base_counter WITH start_val <- val

Init == PI(0)!Init /\ y = 0

Next == x' = x /\ y' = y
====
