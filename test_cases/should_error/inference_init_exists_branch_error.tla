---- MODULE inference_init_exists_branch_error ----
EXTENDS Integers
VARIABLE x
Init == \E v \in {0, 1} : x = 10 \div (1 - v)
Next == x' = x
====
