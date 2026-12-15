---- MODULE Hashing ----
EXTENDS Naturals

Combine(data, oldHash) == data + oldHash

ASSUME
    /\ \A data, oldHash, newHash :
        Combine(data, oldHash) = newHash => newHash \in Nat

NoHash == CHOOSE h : h \notin Nat

Step(n) == (n + 1) % 3

====
