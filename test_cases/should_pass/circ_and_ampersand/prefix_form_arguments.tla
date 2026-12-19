---- MODULE prefix_form_arguments ----
EXTENDS Naturals, Integers, Sequences
VARIABLE x
Apply(F(_, _)) == F(1, 2)
Init == x = -(5, 2)
Next == UNCHANGED x
Inv == /\ x = 3
       /\ -(1, 2) * 3 = -3
       /\ -(2) = 0 - 2
       /\ 4 - -(1, 2) = 5
       /\ =(\A a, b \in {1} : a = b, TRUE)
       /\ =(\E a \in {1}, b \in {2} : a < b, TRUE)
       /\ +(LET f(a, b) == a IN f(1, 2), 2) = 3
       /\ *(CHOOSE a \in {2} : TRUE, [i \in {1} |-> 3][1]) = 6
       /\ \o(<<(1)>>, <<{y \in {1, 2} : y > 1}>>) = <<1, {2}>>
       /\ +(Apply(LAMBDA a, b : a + b), 1) = 4
====
