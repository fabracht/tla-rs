---- MODULE InfixForward ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next ==
  LET RECURSIVE _ ++ _
      Step == x ++ 1
      a ++ b == IF b = 0 THEN x < 3 /\ x' = a + 1 ELSE a ++ (b - 1)
  IN Step
====
