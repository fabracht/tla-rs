---- MODULE action_property_reads_generated ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Prop == [][TLCGet("generated") # 3]_x
====
