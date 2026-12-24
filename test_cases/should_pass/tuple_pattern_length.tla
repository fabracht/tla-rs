---- MODULE tuple_pattern_length ----
EXTENDS Naturals, Sequences
CONSTANT M
VARIABLES x, y
Mixed == {<<1, 2, 3>>, <<4, 5>>, <<6>>, <<>>}
Init == x = 0 /\ y = 0
Next == \/ \E <<p, q>> \in Mixed : x' = p /\ y' = q
        \/ \E <<p, q>> \in {<<1, 2, 3>>} : x' = p /\ y' = q
Quantifiers ==
    /\ ~ \E <<p, q>> \in {<<0, 2, 3>>} : p = 0
    /\ ~ \E <<p, q>> \in {<<0>>} : p = 0
    /\ ~ \E <<p, q>> \in {<<>>} : TRUE
    /\ ~ \E <<p, q>> \in {1, 2} \X {3} \X {4} : TRUE
    /\ ~ \E <<p, q>> \in {[k \in {2, 3} |-> 0]} : TRUE
    /\ ~ \E <<p, q>> \in {[a |-> 1, b |-> 2, c |-> 3]} : TRUE
    /\ ~ \E <<p, q>> \in {M} : TRUE
    /\ \E <<p, q>> \in Mixed : p = 4 /\ q = 5
    /\ \A <<p, q>> \in Mixed : p = 4 /\ q = 5
    /\ \A <<p, q>> \in {<<1, 2, 3>>, M} : FALSE
    /\ \E <<p, q>> \in {<<1, 2>>}, <<r, s>> \in {<<1, 2, 3>>, <<3, 4>>} : p + s = 5
    /\ ~ \E <<p, <<q, r>>>> \in {<<1, <<2, 3, 4>>>>, <<1, 2, 3>>} : TRUE
Choices ==
    /\ (CHOOSE <<p, q>> \in Mixed : TRUE) = <<4, 5>>
    /\ (CHOOSE <<p, q>> \in {[k \in {2, 3} |-> 0], <<4, 5>>} : TRUE) = <<4, 5>>
    /\ (CHOOSE <<p, q>> \in {M, <<4, 5>>} : TRUE) = <<4, 5>>
Filters ==
    /\ {<<p, q>> \in Mixed : TRUE} = {<<4, 5>>}
    /\ {<<p, q>> \in {[k \in {2, 3} |-> 0], <<4, 5>>} : TRUE} = {<<4, 5>>}
    /\ <<1, 2, 3>> \notin {<<p, q>> \in Seq(Nat) : TRUE}
    /\ <<1, 2>> \in {<<p, q>> \in Seq(Nat) : p < q}
    /\ <<4, 5>> \in {<<p, q>> \in Mixed \cap Seq(Nat) : TRUE}
Functions ==
    /\ [<<p, q>> \in Mixed |-> p + q][4, 5] = 9
    /\ [<<p, q>> \in Mixed, r \in {1} |-> p + r][<<4, 5>>, 1] = 5
    /\ LET f[<<p, q>> \in {<<1, 2, 3>>, <<0, 5>>, <<4, 5>>}] ==
               IF p = 0 THEN q ELSE f[<<0, q>>]
       IN f[<<4, 5>>] = 5
FunctionsEqualToTuples ==
    LET S == {[k \in {1, 2} |-> 7]}
    IN  /\ \E <<p, q>> \in S : p = 7
        /\ \A <<p, q>> \in S : q = 7
        /\ (CHOOSE <<p, q>> \in S : TRUE) = <<7, 7>>
        /\ {<<p, q>> \in S : p = q} = {<<7, 7>>}
        /\ {p + q : <<p, q>> \in S} = {14}
        /\ [<<p, q>> \in S |-> p][7, 7] = 7
EmptyBounds ==
    /\ ~ \E <<p, q>> \in SUBSET {1}, r \in {} : TRUE
    /\ ~ \E r \in {}, <<p, q>> \in SUBSET {1} : TRUE
    /\ ~ \E <<p, q>> \in {"ab"}, r \in {1}, s \in {} : TRUE
    /\ ~ \E <<p, q>> \in {"ab"}, <<r, s>> \in {} : TRUE
    /\ ~ \E <<p, q>> \in {5}, <<r, s>> \in {<<1, 2, 3>>} : TRUE
    /\ ~ \E <<p, q>> \in {<<1, 2, 3>>}, <<r, s>> \in {5} : TRUE
    /\ \A <<p, q>> \in SUBSET {1}, r \in {} : FALSE
    /\ \A r \in {}, <<p, q>> \in SUBSET {1} : FALSE
    /\ {p : <<p, q>> \in {1, 2}, r \in {}} = {}
    /\ {p : r \in {}, <<p, q>> \in {1, 2}} = {}
    /\ {0 : <<p, q>> \in {<<1, 2, 3>>}, r \in {}} = {}
    /\ DOMAIN [<<p, q>> \in {1, 2}, r \in {} |-> p] = {}
    /\ DOMAIN [r \in {}, <<p, q>> \in {1, 2} |-> p] = {}
Inv ==
    /\ Quantifiers
    /\ Choices
    /\ Filters
    /\ Functions
    /\ FunctionsEqualToTuples
    /\ EmptyBounds
Steps == <<x, y>> \in {<<0, 0>>, <<4, 5>>}
====
