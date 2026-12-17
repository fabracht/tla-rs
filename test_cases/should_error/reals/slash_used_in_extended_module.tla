---- MODULE slash_used_in_extended_module ----
EXTENDS slash_integer_division_module
VARIABLE x
a / b == a * 100 + b
Init == x = <<Half, 7 / 2>>
Next == x' = x
Inv == x = <<3, 702>>
====
