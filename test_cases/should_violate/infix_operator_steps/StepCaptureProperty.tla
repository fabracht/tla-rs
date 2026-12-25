---- MODULE StepCaptureProperty ----
EXTENDS StepOperators
VARIABLE x

a ** b == a' = b
Never(r) == \A q \in 0..1 : ~(r + q) ** 4 /\ ~Set(r + q, 4)

Init == x = 0
Next == x' \in 0..3
Property == [][LET q == x IN LET F(a) == a + q IN Never(F(1))]_x
====
