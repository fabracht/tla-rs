---- MODULE WithoutVariables ----
EXTENDS Integers
M(K) == INSTANCE ConstrainedBy WITH N <- 1, Limit <- K
Above == M(5)!Above
Spec == Above /\ [][TRUE]_<<>>
====
