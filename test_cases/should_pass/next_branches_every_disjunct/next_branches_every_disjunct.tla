---- MODULE next_branches_every_disjunct ----
EXTENDS Integers, TLC
VARIABLE x
M == INSTANCE NBEInst
H(a) == a > -1 \/ TLCSet(2, a)
Init == x = 0
Next == /\ x < 1
        /\ \A i \in {1, 2} : (i > 0 \/ TLCSet(2, i))
        /\ IF x = 0 THEN (TRUE \/ TLCSet(2, x)) ELSE TRUE
        /\ CASE x = 0 -> (TRUE \/ TLCSet(2, x)) [] OTHER -> TRUE
        /\ LET y == x IN (y > -1 \/ TLCSet(2, y))
        /\ H(x)
        /\ M!W(x)
        /\ (x = 0 => (TRUE \/ TLCSet(2, x)))
        /\ \E j \in {7, 8} : TLCSet(2, j)
        /\ x' = x + 1
====
