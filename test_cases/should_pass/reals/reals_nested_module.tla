---- MODULE reals_nested_module ----
EXTENDS Integers
VARIABLE x
---- MODULE Inner ----
EXTENDS Reals
Half == 4 / 2
====
a / b == a * 100 + b
Init == x = 7 / 2
Next == x' = x
Inv == x = 702
====
