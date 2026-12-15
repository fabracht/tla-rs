---- MODULE set_map_multi_name_binder ----
EXTENDS Naturals, Sequences, FiniteSets
VARIABLE x

Pos == {<<a, b>> : a, b \in 1..2}
SubSeqs(s) == {SubSeq(s, i + 1, j) : i, j \in 0..Len(s)}
Mixed == {a * 100 + b * 10 + c : a, b \in 1..2, c \in 3..5}
Tup == {a + b : <<a, b>> \in (1..3) \X (1..3)}

Total == Cardinality(Pos) + Cardinality(SubSeqs(<<1, 2, 3>>)) + Cardinality(Mixed) + Cardinality(Tup)

Init == x = 0
Next == x < Total /\ x' = x + 1
Inv == /\ Pos = {<<1, 1>>, <<1, 2>>, <<2, 1>>, <<2, 2>>}
       /\ SubSeqs(<<1, 2, 3>>) = {<<>>, <<1>>, <<2>>, <<3>>, <<1, 2>>, <<2, 3>>, <<1, 2, 3>>}
       /\ Mixed = {113, 114, 115, 123, 124, 125, 213, 214, 215, 223, 224, 225}
       /\ Tup = 2..6
====
