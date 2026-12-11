---- MODULE separator_then_closing_line ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == x < 1
---- ====
