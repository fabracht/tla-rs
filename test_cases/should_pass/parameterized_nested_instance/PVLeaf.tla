---- MODULE PVLeaf ----
EXTENDS Naturals
VARIABLE z
CONSTANT Lim
Inc == z < Lim /\ z' = z + 1
Keep == UNCHANGED z
CanInc == ENABLED Inc
====
