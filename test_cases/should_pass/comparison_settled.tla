---- MODULE comparison_settled ----
EXTENDS Integers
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
    /\ ~({TRUE, -1} \subseteq Nat)
    /\ ~({1, "a"} \subseteq {"b"})
    /\ {1, "a"} # {}
    /\ "a" \in (1..3) \cup {"a"}
    /\ {<<k, "a">> : k \in 1..40} # {<<k, "b">> : k \in 1..40}
    /\ <<41, 1>> \notin {<<k, "a">> : k \in 1..40}
    /\ [a |-> <<1, {2}>>, b |-> "x"] # [a |-> <<2, {"a"}>>, b |-> 1]
    /\ [k \in {1, 2} |-> 0] # [k \in {"a"} |-> 0]
    /\ [a |-> 1] # [k \in {2, 3} |-> 0]
====
