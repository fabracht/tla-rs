---- MODULE integers_in_instance_after_call ----
EXTENDS Integers
VARIABLE x
P(k) == INSTANCE integers_in_instance_after_call_module WITH y <- x
RECURSIVE Rec(_, _)
Rec(F(_), a) == IF a = 0
                THEN F(a) + a + a + a + a + a + a + a + a + a + a + a
                ELSE Rec(F, a - 1)
Id(a) == a
Init == x = Rec(Id, 2)
Next == P(1)!Pick /\ x = 5
====
