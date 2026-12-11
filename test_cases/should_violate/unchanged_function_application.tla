---- MODULE unchanged_function_application ----
EXTENDS Naturals
VARIABLES f, q
Init == f = <<0, 0>> /\ q = 0
Next == \E i \in 1..2 : /\ f' = [f EXCEPT ![3 - i] = 1 - @]
                        /\ UNCHANGED f[i]
                        /\ q' = q
Inv == f /= <<1, 1>>
====
