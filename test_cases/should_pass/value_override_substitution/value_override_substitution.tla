---- MODULE value_override_substitution ----
EXTENDS Naturals
CONSTANT K
None == CHOOSE v : v \notin {1, 2}
VARIABLE x
Init == x = K
Next == x' = x
InvValue == x = None
====
