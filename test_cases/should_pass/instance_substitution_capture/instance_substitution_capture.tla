---- MODULE instance_substitution_capture ----
EXTENDS Naturals
VARIABLE y
a \oplus b == a * b * 10
I == INSTANCE KQ WITH c <- y
P(k) == INSTANCE KQ WITH c <- y + k
Q(k) == INSTANCE KQ WITH c <- k
N == INSTANCE KN
Init == y = 0
Next == UNCHANGED y
InvOp == I!Op(5) = 5 /\ P(0)!Op(5) = 5
InvParam == Q(1)!Dbl(5) = 10 /\ Q(1)!Get = 1
InvInfix == N!GetJ = 2
====
