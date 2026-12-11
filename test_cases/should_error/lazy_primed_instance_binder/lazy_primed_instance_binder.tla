---- MODULE lazy_primed_instance_binder ----
EXTENDS Integers
VARIABLE x
I == INSTANCE Lib
Init == x = 0
Next == x' = 1 - x /\ I!Op(IF x' = 1 - x THEN 1 \div 0 = 1 ELSE TRUE)
====
