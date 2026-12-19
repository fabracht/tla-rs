---- MODULE subexpression_imported ----
EXTENDS SelectedMid
I == INSTANCE SelectedBase WITH K <- 2
J(k) == INSTANCE SelectedBase WITH K <- k
Init == y = 0
Next == Steps(2)!1 \/ Steps(2)!2
Extended == Inv!1
Instanced == I!Inv!1
Parameterized == J(2)!Inv!1
Stepped == [][I!Steps(2)!1 \/ I!Steps(2)!2]_y
====
