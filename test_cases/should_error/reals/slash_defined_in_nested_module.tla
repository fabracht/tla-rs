---- MODULE slash_defined_in_nested_module ----
EXTENDS Integers
VARIABLE x
---- MODULE Inner ----
EXTENDS Integers
a / b == a * 10 + b
====
Init == x = 7 / 2
Next == x' = x
Inv == TRUE
====
