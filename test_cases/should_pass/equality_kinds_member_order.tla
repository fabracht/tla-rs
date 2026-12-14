---- MODULE equality_kinds_member_order ----
EXTENDS Integers, Sequences, TLC
CONSTANTS M, N
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv ==
    /\ ({M, 1} = {N, "a"}) = FALSE
    /\ ({TRUE, M} = {1, N}) = FALSE
    /\ ({<<M>>, <<1>>} = {<<N>>, <<"a">>}) = FALSE
    /\ ({<<1>>, <<M>>} = {<<"a">>, <<N>>}) = FALSE
    /\ ({{M}, {1}} = {{N}, {"a"}}) = FALSE
    /\ ({[k |-> M], [k |-> 1]} = {[k |-> N], [k |-> "a"]}) = FALSE
    /\ ((M :> 1 @@ 1 :> 1) = (M :> 2 @@ 1 :> "a")) = FALSE
    /\ ({<<"zz", 1>>, <<"aa", 1>>} = {<<"zz", 2>>, <<"aa", "x">>}) = FALSE
    /\ ([zz |-> 1, aa |-> 1] = [zz |-> 2, aa |-> "x"]) = FALSE
    /\ ([type |-> "req", val |-> "none"] = [type |-> "ack", val |-> 0]) = FALSE
====
