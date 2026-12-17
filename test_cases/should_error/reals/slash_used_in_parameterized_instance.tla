---- MODULE slash_used_in_parameterized_instance ----
EXTENDS Integers
VARIABLE x
a / b == a * 100 + b
I(k) == INSTANCE slash_integer_division_parameter WITH K <- k
Init == x = I(7)!Half
Next == x' = x
Inv == x = 3
====
