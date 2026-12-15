---- MODULE bound_name_defined_twice ----
EXTENDS Naturals
VARIABLE x
MapNames == {a : a, a \in 1..2}
MapBounds == {a : a \in 1..2, a \in 3..4}
MapTuple == {a : <<a, b>> \in {<<1, 2>>}, a \in 1..2}
ForallNames == \A a, a \in 1..2 : TRUE
ForallBounds == \A a \in 1..2, a \in 3..4 : TRUE
ExistsTuple == \E <<a, b>> \in {<<1, 2>>}, a \in 1..2 : TRUE
FnNames == [a, a \in 1..2 |-> 1]
FnBounds == [a \in 1..2, a \in 3..4 |-> 1]
fn[a \in 1..2, a \in 3..4] == 1
Distinct == \A a, b \in 1..2 : {c + d : c, d \in 1..a} = 2..(2 * a) /\ [e \in 1..2, f \in 1..b |-> e][a, b] = a
Init == x = 0
Next == x' = x
====
