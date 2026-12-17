---- MODULE slash_used_in_named_instance ----
EXTENDS Integers
VARIABLE x
a / b == a * 100 + b
I == INSTANCE slash_integer_division_module
Init == x = I!Half
Next == x' = x
Inv == x = 3
====
