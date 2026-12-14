---- MODULE random_element_argument ----
EXTENDS Naturals, TLC
VARIABLE x
RECURSIVE Id(_)
Id(a) == IF FALSE THEN Id(a) ELSE a
F(v) == Id(v) = Id(v)
Init == x \in 1..5
Next == x' = x
Inv1 == F(RandomElement(1..100000))
Inv2 == LET r == RandomElement(1..100000) IN Id(r) = Id(r)
====
