---- MODULE comparison_settled ----
EXTENDS Naturals
CONSTANT M
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv ==
    /\ {1, 2} # {"a"}
    /\ {<<1>>} # {<<"a">>, <<"b">>}
    /\ {} # {1}
    /\ {M, 1} # {1}
    /\ M \notin {1, 2}
    /\ <<5, "q">> \notin {1} \X {2}
    /\ <<"z">> \notin {<<1, 2>>, <<"a", "b">>}
    /\ [t |-> "p", v |-> 1] \notin {[t |-> "q", v |-> "z"], [t |-> "p", w |-> 1]}
    /\ ~({3, 4} \subseteq {1, 2})
    /\ [k \in {1, 2} |-> 0] # [k \in {"a"} |-> 0]
    /\ [a |-> 1] # [k \in {2, 3} |-> 0]
====
