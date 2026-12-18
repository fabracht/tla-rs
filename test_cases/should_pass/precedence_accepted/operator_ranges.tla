---- MODULE operator_ranges ----
EXTENDS Integers, Bags
VARIABLE x
a \prec b == a < b
a \star b == a * b
a \uplus b == a \ b
a ^^ b == a \cup b
a %% b == a % b
B == SetToBag({"e"})
Init == /\ x \in 0..1
        /\ 7 % 2 * 3 = 1
        /\ 2 * 3 % 4 = 2
        /\ 7 %% 2 * 3 = 1
        /\ B (+) B (-) (B (+) B) = B
        /\ 1 \prec 0 + 2
        /\ 1 + 2 \star 3 = 7
        /\ {1, 2} \cup {2} \uplus {2} = {1, 2}
        /\ SUBSET {1} ^^ {2} = SUBSET {1, 2}
        /\ -2 * 3 + 1 = -5
        /\ - 1 .. 1 = {-1, 0, 1}
Next == UNCHANGED x
====
