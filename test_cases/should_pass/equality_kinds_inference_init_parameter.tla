---- MODULE equality_kinds_inference_init_parameter ----
VARIABLE y
Assign(v, e) == v = e
Init == Assign(y, "a") \/ Assign(y, <<>>)
Next == UNCHANGED y
====
