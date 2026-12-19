---- MODULE infix_symbol_precedence_conflict ----
EXTENDS Integers
VARIABLE x
a & b == a * b
a | b == a - b
AmpersandTimes == 2 & 3 * 2
PlusPipe == 1 + 2 | 3
Init == x = 2 & 3
Next == UNCHANGED x
Inv == x = 6
====
