---- MODULE tuple_pattern_growing ----
EXTENDS Naturals, FiniteSets
VARIABLES n, rel
Init == n = 0 /\ rel = {<<i, 0>> : i \in 1..6}
Next ==
    /\ n < 3
    /\ n' = n + 1
    /\ rel' = rel \cup {IF n = 1 THEN <<100, 0, 0>> ELSE <<10 + n, 0>>}
Pairs == IF n < 2 THEN 6 + n ELSE 5 + n
Inv ==
    /\ \A <<p, q>> \in rel : p < 100
    /\ ~ \E <<p, q, r>> \in rel : p < 100
    /\ Cardinality({<<p, q>> \in rel : TRUE}) = Pairs
    /\ n < 2 => Cardinality({p : <<p, q>> \in rel}) = Pairs
====
