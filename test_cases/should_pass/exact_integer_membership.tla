---- MODULE exact_integer_membership ----
EXTENDS Integers, Sequences
VARIABLE x
S == Nat
I == Int
f[n \in Nat] == IF n = 0 THEN 0 ELSE f[n - 1] + 1
Init == x = 1000 /\ x \in Nat
Next == x' = x + 1000 /\ x' \in Nat /\ x' \notin {0} /\ x < 3000
InvNat == x \in Nat
InvNotIn == ~(x \notin Nat)
InvNotInInt == -x \notin Nat
InvInt == -x \in Int
InvDef == x \in S /\ -x \in I
InvSubseteq == {x} \subseteq Nat
InvSubsetNat == {x} \in SUBSET Nat
InvRecord == [a |-> x] \in [a : Nat]
InvFn == [y \in {1} |-> x] \in [{1} -> Nat]
InvSeq == <<x>> \in Seq(Nat)
InvTimes == <<x, x>> \in Nat \X Nat
InvMinus == x \in Nat \ {0}
InvCup == x \in Nat \cup {-1}
InvFilter == x \in {n \in Nat : n > 5}
InvIntDiff == -x \in Int \ Nat
InvRecursive == f[150] = 150
Prop == x \in Nat
AlwaysProp == [](x \in Nat)
====
