---- MODULE label_with_parameters ----
EXTENDS Naturals

VARIABLE x

Init == x = 0

Next == \E i \in 0..1 : x' = i
     \/ lbl(i) :: x' = 3

Inv == x # 3
====
