---- MODULE subexpression_selector_not_a_name ----
EXTENDS Naturals
VARIABLE x
Y == 1
Parenthesized == (Y)!:
Primed == x'!:
Valid == Y!: = 1
Init == x = 0
Next == x' = x
====
