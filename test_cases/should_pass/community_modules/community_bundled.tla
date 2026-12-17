---- MODULE community_bundled ----
EXTENDS Naturals, Sequences, SequencesExt, FiniteSetsExt, Functions, Relation, UndirectedGraphs
VARIABLE s
Init == s = <<>>
Next == \E e \in 1..3 : ~Contains(s, e) /\ s' = Append(s, e)
Folds ==
    /\ FoldSet(LAMBDA a, b : a - b, 0, {1, 2, 3}) = 2
    /\ FoldSet(LAMBDA a, b : <<a>> \o b, <<>>, {3, 1, 2}) = <<3, 2, 1>>
    /\ FoldSeq(LAMBDA a, b : <<a>> \o b, <<>>, s) = Reverse(s)
    /\ FoldFunction(LAMBDA a, b : a - b, 10, [i \in 1..3 |-> i]) = -8
    /\ FoldFunctionOnSet(LAMBDA a, b : a - b, 10, [i \in 1..3 |-> i * 10], {3, 1}) = 30
    /\ SumSet(ToSet(s)) = FoldLeft(LAMBDA a, b : a + b, 0, s)
Sequences ==
    /\ SetToSeq(ToSet(s)) = SetToSortSeq(ToSet(s), <)
    /\ IsInjective(s)
    /\ Len(s) <= 3
Relations ==
    /\ IsTransitive([a, b \in 1..3 |-> a < b], 1..3)
    /\ ConnectedComponents([node |-> 1..3, edge |-> {{1, 2}}]) = {{1, 2}, {3}}
Inv == Folds /\ Sequences /\ Relations
====
