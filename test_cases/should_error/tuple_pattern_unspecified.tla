---- MODULE tuple_pattern_unspecified ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Bound(e) == x = 0 => e
ExistsString == Bound(\E <<p, q>> \in {"ab"} : TRUE)
ForallInteger == Bound(\A <<p, q>> \in {5} : TRUE)
ChooseSet == Bound((CHOOSE <<p, q>> \in {{1, 2}} : TRUE) = {1, 2})
FilterRecord == Bound({<<p, q>> \in {[a |-> 1, b |-> 2]} : TRUE} = {})
ExistsOfTwo == Bound(\E <<p, q>> \in {5}, r \in {1} : TRUE)
MapOfTwo == Bound({0 : <<p, q>> \in {<<1, 2, 3>>}, <<r, s>> \in {<<1>>}} = {})
MapLonger == Bound({0 : <<p, q>> \in {<<1, 2, 3>>, <<4, 5>>}} = {0})
MapFunction == Bound({0 : <<p, q>> \in {[k \in {2, 3} |-> 0]}} = {0})
FunctionLonger == Bound([<<p, q>> \in {<<1, 2, 3>>} |-> 0][1, 2, 3] = 0)
FunctionDomain == Bound(DOMAIN [<<p, q>> \in {<<1, 2, 3>>} |-> 0] = {<<1, 2, 3>>})
FunctionOfTwo == Bound([<<p, q>> \in {<<1, 2, 3>>}, r \in {1} |-> 0][<<1, 2, 3>>, 1] = 0)
====
