---- MODULE let_recursive_after_definition ----
EXTENDS Naturals
VARIABLE x

F(n) == LET One == 1
            RECURSIVE G(_)
            G(k) == IF k = 0 THEN 0 ELSE One + G(k - 1)
        IN G(n)

H(n) == LET Two == 2
            RECURSIVE Sum(_), Double(_)
            Sum(k) == IF k = 0 THEN 0 ELSE k + Sum(k - 1)
            Double(k) == IF k = 0 THEN 0 ELSE Two + Double(k - 1)
            Three == 3
        IN Sum(n) + Double(n) + Three

Init == x = 0
Next == x < F(3) + H(2) /\ x' = x + 1
Inv == F(3) = 3 /\ H(2) = 10
====
