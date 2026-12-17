---- MODULE slash_used_before_let_definition ----
EXTENDS Integers
VARIABLE x
Early == LET f == 7 / 2
             a / b == a * 10 + b IN f
Init == x = Early
Next == x' = x
Inv == x = 3
====
