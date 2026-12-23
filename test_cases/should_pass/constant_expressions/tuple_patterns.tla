---- MODULE tuple_patterns ----
EXTENDS Integers, Sequences

VARIABLE x

Mixed == {<<1, 2>>, <<3, 4, 5>>, <<6, <<7, 8>>>>, [k \in {1, 2} |-> 9]}

Pairs == {<<p, q>> \in Mixed : TRUE}

Triples == {<<p, q, r>> \in Mixed : TRUE}

Nested == {<<p, <<q, r>>>> \in {<<6, <<7, 8>>>>} : TRUE}

Shaped(n) == {<<p, q>> \in {<<n, n>>, <<n, n, n>>} : TRUE}

Points == {1, "a", <<1, 2>>, <<1, "a">>, <<"a", 1>>, [a |-> 1, b |-> 2], {1}, {"a"}, {1, "a"}}

Same[p \in Points] == p

Sum[<<p, q>> \in {<<1, 2>>, <<3, 4>>}] == p + q

Init == x = 0

Next == x < 4 /\ x' = x + 1

InvPatterns ==
  /\ Pairs = {<<1, 2>>, <<6, <<7, 8>>>>, <<9, 9>>}
  /\ Triples = {<<3, 4, 5>>}
  /\ Nested = {<<6, <<7, 8>>>>}
  /\ {<<p, q>> \in {<<1, 2>>, <<3, 4, 5>>} : TRUE} = {<<1, 2>>}
  /\ {<<p, q, r>> \in {<<1, 2>>, <<3, 4, 5>>} : TRUE} = {<<3, 4, 5>>}

InvState == Shaped(x) = {<<x, x>>} /\ \A n \in 1..3 : Shaped(n) = {<<n, n>>}

InvKeptPoints ==
  /\ Same[1] = 1
  /\ Same["a"] = "a"
  /\ Same[<<1, "a">>] = <<1, "a">>
  /\ Same[<<"a", 1>>] = <<"a", 1>>
  /\ Same[<<1, 2>>] = <<1, 2>>
  /\ Same[[a |-> 1, b |-> 2]] = [a |-> 1, b |-> 2]
  /\ Same[{1}] = {1}
  /\ Same[{"a"}] = {"a"}
  /\ Same[{1, "a"}] = {1, "a"}
  /\ Sum[1, 2] = 3
  /\ Sum[<<3, 4>>] = 7
====
