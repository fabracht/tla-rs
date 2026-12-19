---- MODULE circ_sequences ----
EXTENDS Sequences, Naturals
VARIABLE x
Init == x = <<1>> \circ <<2>>
Next == Len(x) < 4 /\ x' = x \circ <<Len(x) + 1>>
Inv == /\ "ab" \circ "c" = "abc"
       /\ Len(<<1>> \circ <<2>> \o <<3>>) = 3
       /\ 1 + Len(<<1>> \circ <<2>>) = 3
       /\ \circ(<<1>>, <<"a">>) = <<1, "a">>
       /\ x = SubSeq(<<1, 2, 3, 4>>, 1, Len(x))
====
