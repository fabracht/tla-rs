---- MODULE equality_kinds_init_constraint ----
VARIABLE y
Init == y = "a" /\ y = <<1>>
Next == UNCHANGED y
Inv == TRUE
====
