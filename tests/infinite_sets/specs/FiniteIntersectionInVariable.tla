---- MODULE FiniteIntersectionInVariable ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES s, n
Init == s = {1000} /\ n = 0
Next == n < 3 /\ n' = n+1 /\ s' = (Nat \ {n}) \cap (s \cup {n, 2000+n})
T == s \subseteq Nat /\ (n=3 => s = {1000,2000,2001,2002})
====
