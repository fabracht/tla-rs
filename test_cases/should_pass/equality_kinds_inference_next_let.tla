---- MODULE equality_kinds_inference_next_let ----
VARIABLE y
Init == y = <<>>
Next == LET t == y' IN t = <<>> \/ t = "a"
====
