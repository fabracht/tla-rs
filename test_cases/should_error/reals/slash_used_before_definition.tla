---- MODULE slash_used_before_definition ----
EXTENDS Integers
VARIABLE x
Early == 7 / 2
a / b == a * 100 + b
Init == x = <<Early, 7 / 2>>
Next == x' = x
Inv == x = <<>>
====
