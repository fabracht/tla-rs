---- MODULE costly ----
EXTENDS Integers

CONSTANT N

VARIABLE x

Node == 1..N

Ring == CHOOSE r \in [Node -> Node] : \A n \in Node : r[n] = IF n = N THEN 1 ELSE n + 1

Before(f) == [m \in Node |-> CHOOSE n \in Node : f[n] = m]

At[i \in 0..N] == IF i = 0 THEN 1 ELSE Before(Ring)[At[i - 1]]

Tuples == UNION {[1..n -> 1..3] : n \in 0..8}

Rising == {f \in [Node -> 0..5] : \A n \in Node : f[n] >= 0}

Init == x \in 0..2000

Next == UNCHANGED x

InvFunction == At[N] = 1

InvUnion == [i \in 1..8 |-> 1 + (x % 3)] \in Tuples

InvFilter == [n \in Node |-> x % 6] \in Rising
====
