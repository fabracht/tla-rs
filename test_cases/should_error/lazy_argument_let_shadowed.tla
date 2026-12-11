---- MODULE lazy_argument_let_shadowed ----
EXTENDS Integers
VARIABLE x
RECURSIVE Op(_)
Op(a) == LET G(w) == w IN a = 1
Init == x = 0
Next == UNCHANGED x
InvShadowed == LET G(w) == w \div 0 IN Op(G(1))
====
