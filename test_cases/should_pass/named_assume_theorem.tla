---- MODULE named_assume_theorem ----
EXTENDS Naturals
CONSTANT N
ASSUME Pos == N > 0
ASSUME Pos
THEOREM T1 == \A n \in 0..3 : n + n >= n
ASSUME T1
LEMMA L1 == N + 1 > N
PROOF OBVIOUS
COROLLARY C1 == L1 /\ T1
BY L1
THEOREM Seq == ASSUME NEW m \in Nat PROVE m + 0 = m
THEOREM InvT == N < 0
THEOREM N >= 0
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
Inv == x < 2 /\ C1 /\ Pos
====
