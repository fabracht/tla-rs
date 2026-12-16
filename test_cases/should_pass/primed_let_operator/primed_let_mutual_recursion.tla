---- MODULE primed_let_mutual_recursion ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ (LET RECURSIVE Ev(_), Od(_)
                                    Ev(n) == IF n = 0 THEN TRUE ELSE Od(n - 1)
                                    Od(n) == IF n = 0 THEN FALSE ELSE Ev(n - 1)
                                IN Ev(x))' = (x' % 2 = 0)
Inv == TRUE
====
