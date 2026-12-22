---- MODULE UserSubset ----
EXTENDS Integers
VARIABLE x

A \subset B == A \subseteq B /\ A # B
A \supset B == B \subset A
A \supseteq B == B \subseteq A
Holds(_ \sqsubset _, S, T) == S \sqsubset T

Init == x = {1}
Next == UNCHANGED x

Inv ==
  /\ ~({1} \subset (Nat \cap {1}))
  /\ x \subset {1, 2}
  /\ ~(x \subset x)
  /\ {1, 2} \supset x
  /\ x \supseteq x
  /\ x ⊂ {1, 2}
  /\ x ⊇ {}
  /\ Holds(\subset, x, {1, 2})
====
