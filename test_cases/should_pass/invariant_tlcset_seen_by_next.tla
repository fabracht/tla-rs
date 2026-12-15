---- MODULE invariant_tlcset_seen_by_next ----
EXTENDS Integers, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0 /\ TLCSet(2, 0)
Next == x < 2 /\ x' \in {x + 1, x + 10} /\ y' = TLCGet(2)
Count == TLCSet(2, TLCGet(2) + 1)
Order == <<x, y>> \in {<<0, 0>>, <<1, 1>>, <<10, 2>>, <<2, 3>>, <<11, 4>>}
====
