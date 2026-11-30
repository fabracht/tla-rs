---- MODULE value_override_local ----
EXTENDS Naturals, VOLocalBase
VARIABLE x
Init == x = BaseVal
Next == x' = x
Inv == x # 7
====
