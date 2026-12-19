---- MODULE subexpression_scope ----
EXTENDS Naturals
VARIABLE x
S == {1, 2, 3}
Product == S \X {4} \X {5}
Grouped == (S \X {4}) \X {5}
Nested == CASE 1 = 2 -> 5 [] 2 = 2 -> CASE FALSE -> 6 [] TRUE -> 7 [] OTHER -> 8
Found == \E k \in {1, 2} : x + k = 3
Inc(a) == a + 1
Each == [y \in S |-> y * 3]
Labeled == \A y \in S : lp(y) :: y + 1 > 1
Tupled == \A <<p, q>> \in S \X S : p + q > 1
k == 100
a == 50
y == 99
Checks == /\ Product!1 = S /\ Product!2 = {4} /\ Product!3 = {5}
          /\ Grouped!1 = S \X {4} /\ Grouped!2 = {5}
          /\ Nested!2!2 = 7 /\ Nested!2!1 = (2 = 2)
          /\ Inc(3)!1 = 3
          /\ Each!(2) = 6
          /\ Tupled!1 = S \X S /\ Tupled!(1, 2) /\ ~Tupled!(0, 1)
          /\ Labeled!lp(1) = TRUE /\ Labeled!(0) = FALSE
ASSUME Checks
Init == x = 1
Next == x' = x
Inv == Found!(2)
====
