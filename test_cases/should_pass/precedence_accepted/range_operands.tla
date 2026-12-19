---- MODULE range_operands ----
EXTENDS Integers, Sequences
VARIABLE x
U == {{1}}
seq == <<5, 6, 7>>
n == 2
Init == /\ x \in 1..2 \cup 4..5
        /\ 0..2*n \cup {-1} = -1..4
        /\ 1..Len(seq) \ UNION U = {2, 3}
        /\ 1..3 \cap 2..5 = {2, 3}
        /\ 1..2 \cup 4..5 \cup {9} = {1, 2, 4, 5, 9}
        /\ -1..1 \cup {5} = {-1, 0, 1, 5}
        /\ 1..n + 1 = {1, 2, 3}
        /\ {<<1, 1>>} \cup {2} \X {3} = {<<1, 1>>, <<2, 3>>}
        /\ {0} \X {1} \X {2} = {<<0, 1, 2>>}
        /\ ({0} \X {1}) \X {2} = {<<<<0, 1>>, 2>>}
        /\ 1..3 \subseteq 0..2 \cup {3}
        /\ 2..3 \cup {7} \in SUBSET (0..9)
        /\ \A y \in 1..2 \cup 4..5 : y # 3
        /\ \E y \in 0..1 \cup {3} : y = 3
        /\ {y \in 0..1 \cup {3} : TRUE} = {0, 1, 3}
        /\ (CHOOSE y \in 3..3 \cup {} : TRUE) = 3
        /\ [y \in 1..2 \cup {5} |-> y][5] = 5
Next == UNCHANGED x
====
