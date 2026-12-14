---- MODULE inference_guarded_errors ----
EXTENDS Integers
VARIABLES x, y
Lazy(a, b) == y' = b
Init == /\ x \in {0, 1}
        /\ \/ x = 0 /\ y = 0
           \/ x = 1 /\ y = 10 \div x
        /\ \E v \in {0, 2} : v # 0 /\ 10 \div v > 0
Next == \/ /\ x = 0
           /\ x' = 1
           /\ y' = IF y = 0 THEN 1 ELSE 10 \div y
        \/ /\ x = 1
           /\ \E n \in {0, 1} : n # 1 /\ x' = 7 % (1 - n)
           /\ CASE y = 0 -> y' = 0
                [] y # 0 -> y' = 10 \div y
        \/ /\ x = 1
           /\ \E n \in {0, 1} : IF n = 1 THEN FALSE ELSE x' = 1 \div (1 - n)
           /\ (y # 0 => y' = 10 \div y)
           /\ (y = 0 => y' = y)
        \/ /\ x = 1
           /\ x' = 0
           /\ x' = 1
           /\ y' = 1 \div 0
        \/ /\ x = 1
           /\ x' = 1
           /\ Lazy(1 \div 0, y)
        \/ /\ x = 1
           /\ LET d == 1 \div 0 IN x' = x /\ y' = y
====
