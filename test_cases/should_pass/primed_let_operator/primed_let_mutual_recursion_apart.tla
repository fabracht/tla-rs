---- MODULE primed_let_mutual_recursion_apart ----
EXTENDS Naturals
VARIABLE x

Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ (LET RECURSIVE Ev(_), Od(_)
       Ev(n) == IF n = 0 THEN x ELSE Od(n - 1)
       c == 7
       Od(n) == IF n = 0 THEN x ELSE Ev(n - 1)
   IN Ev(2))' = x'
Inv == TRUE
====
