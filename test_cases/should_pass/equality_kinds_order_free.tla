---- MODULE equality_kinds_order_free ----
EXTENDS Integers, Sequences, TLC
CONSTANTS M, N
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv ==
    /\ ([qyy : {2, 3}, qzz : {1}] = [qyy : {2, 4}, qzz : {"x"}]) = FALSE
    /\ (({2, 3} \X {1}) = ({2, 4} \X {"x"})) = FALSE
    /\ [rzz |-> 5, ryy |-> "x"] \notin [ryy : {2, 3}, rzz : {1}]
    /\ [rzz |-> 5, ryy |-> "x"] \notin [{"ryy", "rzz"} -> {1}]
    /\ (M :> 5 @@ 1 :> "x") \notin [{M, 1} -> {1}]
====
