---- MODULE equality_kinds_allowed ----
EXTENDS Integers, Sequences
CONSTANT M
VARIABLE y
Init == y = "a" \/ y = <<>>
Next == y' = "a" \/ y' = <<>>
Inv == /\ M # 1 /\ M # "a" /\ M # {} /\ M # <<1>> /\ 1 # M /\ {1} # M
       /\ M \notin {1, 2} /\ 1 \notin {M}
       /\ M \notin Nat /\ M \notin STRING /\ M \notin [a : {1}]
       /\ M \notin Seq({1}) /\ M \notin [{1} -> {1}]
       /\ <<1, 2>> = [i \in 1..2 |-> i]
       /\ [a |-> 1] = [i \in {"a"} |-> 1]
       /\ <<>> = [i \in {} |-> 1]
       /\ <<1>> # [i \in {2} |-> 1] /\ [i \in {2} |-> 1] # <<1>>
       /\ [a |-> 1] # <<>> /\ <<>> # [a |-> 1]
       /\ <<1, 2>> # [a |-> 1] /\ [i \in {2, 3} |-> 1] # [a |-> 1]
       /\ [a |-> 1, b |-> 2, c |-> 3] # <<1, 2>> /\ [a |-> 1] # [i \in {2, 3} |-> 1]
       /\ [a |-> 1, b |-> 1] # [i \in {M, 2} |-> 1] /\ {[a |-> 1]} # {<<1, 2>>}
       /\ [a |-> 1, b |-> 2] # [a |-> 1] /\ [a |-> 1] # [b |-> "x"]
       /\ {1} # {"a", "b"} /\ <<1>> # <<1, "a">> /\ <<2, 1>> # <<1, "a">>
       /\ <<>> \notin [a : {1}]
====
