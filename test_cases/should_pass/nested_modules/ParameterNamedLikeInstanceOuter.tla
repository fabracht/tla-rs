---- MODULE ParameterNamedLikeInstanceOuter ----
EXTENDS Naturals
CONSTANT k
a ## b == a + 10 * b + k
  ---- MODULE Inner ----
  CONSTANT c
  Q(v) == INSTANCE ParameterNamedLikeInstanceLeaf WITH d <- v
  C == 3 ## Q(2)!Value
  ====
R(Q) == INSTANCE Inner WITH c <- Q
====
