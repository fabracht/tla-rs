---- MODULE lazy_argument_let_operator ----
EXTENDS Integers
VARIABLE x
RECURSIVE Op(_)
Op(a) == \A z \in {5} : a = 0
Init == x = 0
Next == UNCHANGED x
InvLetOperator == \A z \in {0} : LET G(w) == w \div z IN Op(G(1))
====
