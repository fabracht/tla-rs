---- MODULE closing_line_after_text ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
InvSmall == x < 1 ====
