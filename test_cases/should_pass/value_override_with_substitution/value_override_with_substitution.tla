---- MODULE value_override_with_substitution ----
EXTENDS Naturals
N == 5
Seven == 7
VARIABLE x
Init == x = N
Next == x' = x
InvValue == x = 7
====
