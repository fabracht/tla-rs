---- MODULE primed_call_argument_named_like_parameter ----
EXTENDS Naturals
VARIABLES x, done
Big(v) == v >= 2
Check(v) == Big(v)'
Init == x = 0 /\ done = FALSE
Next == x < 2 /\ x' = x + 1 /\ done' = Check(x)
Inv == ~done
====
