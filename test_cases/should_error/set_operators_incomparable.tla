---- MODULE set_operators_incomparable ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
CapMixed == {x, "a"} \cap {0} = {0}
CapOther == {x, 1} \cap {"a"} = {}
MinusMixed == {x, "a"} \ {0} = {"a"}
MinusOther == {x, 1, 2} \ {"a"} = 0..2
MinusRange == (x..3) \ {"a"} = 0..3
CapTuples == {<<x, "a">>} \cap {<<0, 3>>} = {}
MinusRecords == {[a |-> x]} \ {[a |-> "a"]} = {[a |-> 0]}
MinusSets == {{x}} \ {{"a"}} = {{0}}
MinusPowerSet == (SUBSET {x, 1}) \ {{"a"}} = SUBSET {0, 1}
Many == {<<i, x>> : i \in 1..40} \ {<<i, IF i = 7 THEN "a" ELSE 1>> : i \in 1..40} # {}
InIntersection == 0 \in {y \in {"a", 0} \cap {0} : x = 0}
FilterSubtracted == (0 - 1) \in Nat \ {u \in {1, 2} : u = "a" /\ x = 0}
FilterSubtractedInFilter == (0 - 1) \in {s \in Nat \ {u \in {1, 2} : u = "a"} : x = 0}
Within(e, S) == e \in S
FromNat == Within(1 + x, Nat \ {"a"})
WithNat == {x, 1} \cap (Nat \ {"a"}) = {0, 1}
InBoth == Within(1 + x, Nat \cap (Int \ {"a"}))
OutsideNat == Within("b", (Nat \cup {"b"}) \ Nat)
MinusWithNat == {x - 1} \ (Nat \cup {"a"}) = {0 - 1}
CapWithNat == ((x - 3)..3) \cap (Nat \cup {"a"}) = 0..3
BelowNat == Within(x - 1, Int \ (Nat \cup {"a"}))
TextWithNat == {x, "b"} \cap (Nat \cup {"c"}) = {0}
TextMinusNat == {x, "b"} \ (Nat \cup {"c"}) = {"b"}
TextInNat == ~Within("b", Nat \cup {"c"})
Rows(odd) == {<<i, IF i = odd THEN "a" ELSE i>> : i \in 1..100}
RowsMinusRows == Rows(0) \ Rows(x + 7) # {}
Pairs(odd) == {<<{i}, IF i = odd THEN "a" ELSE i>> : i \in 1..200}
ManySets == Pairs(0) \ Pairs(x + 7) = {<<{7}, 7>>}
====
