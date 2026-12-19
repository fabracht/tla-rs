---- MODULE local_symbol_parameterized ----
EXTENDS Integers, Sequences
VARIABLE x
I(p) == INSTANCE LocalInfix
Init == x = 0
Next == UNCHANGED x
Inv == I(0)!\o(<<1>>, <<2>>) = <<1, 2>>
====
