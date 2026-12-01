---- MODULE KALib ----
EXTENDS Sequences
Keep(T(_), s) == [i \in {j \in DOMAIN s : T(s[j])} |-> s[i]]
====
