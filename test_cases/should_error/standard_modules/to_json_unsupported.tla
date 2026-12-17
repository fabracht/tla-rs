---- MODULE to_json_unsupported ----
EXTENDS Naturals, Json
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == ToJson([a |-> x]) # ""
====
