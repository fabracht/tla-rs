---- MODULE let_infix_shadowing ----
EXTENDS Naturals, Sequences
VARIABLE x
a ** b == a * b
Init == x = 0
Next == x' = x
InvTopLevel == (LET a ** b == a + b IN 2 ** 3 = 5) /\ 2 ** 3 = 6
InvBuiltin == (LET a \o b == a + b IN 2 \o 3 = 5) /\ <<1>> \o <<2>> = <<1, 2>>
InvInner == LET a ** b == a + b IN LET a ** b == a - b IN 5 ** 3 = 2
====
