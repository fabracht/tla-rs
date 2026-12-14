---- MODULE arithmetic_ranges ----
EXTENDS Integers
VARIABLE x
Init == /\ x \in -20..20
        /\ (7 % 2) + 1 = 2
        /\ 9 - 3 + 2 = 8
        /\ 1 + 9 - 3 = 7
        /\ -3 + 5 = 2
        /\ 7 - -2 = 9
        /\ - -4 = 4
        /\ 2 * 3 * 4 = 24
        /\ 3 * (-2) = -6
        /\ 10 \div 2 + 6 \div 3 = 7
        /\ 3 + 4 * 2 ^ 2 = 19
        /\ -2 ^ 2 = -4
        /\ x + -1 < x
        /\ x \in 1..2 \/ x \in -2..-1
Next == UNCHANGED x
====
