---- MODULE nested_operator_argument_prime ----
EXTENDS Integers, ApLib
VARIABLE x
Chk(v) == x' # v
Twice(v) == Apply(Chk, v)
Init == x = 0
Next == x' = (x + 1) % 3 /\ Apply(Twice, 5)
Inv == x \in 0..2
====
