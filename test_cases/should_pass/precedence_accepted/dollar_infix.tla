---- MODULE dollar_infix ----
EXTENDS Integers
VARIABLE x
a $ b == a - b
Init == /\ x \in {10 $ 3 $ 2, 2 ^ 2 $ 1, $(9, 2)}
        /\ {7 $ 2} \cup {1} = {1, 5}
Next == UNCHANGED x
====
