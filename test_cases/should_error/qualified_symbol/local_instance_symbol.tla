---- MODULE local_instance_symbol ----
EXTENDS Integers, Sequences
VARIABLE x
I == INSTANCE LocalInfix
Init == x = 0
Next == UNCHANGED x
Inv == I!\o(<<1>>, <<2>>) = <<1, 2>>
====
