---- MODULE community_graphs_checks_first ----
EXTENDS Naturals, Graphs
VARIABLE x

U == INSTANCE UndirectedGraphs

Init == x = 0
Next == UNCHANGED x

Checked ==
    /\ ~AreConnectedIn(5, 1, [node |-> {1, 2}, edge |-> {<<1, "a">>}])
    /\ AreConnectedIn(1, 1, [node |-> {1, 2}, edge |-> {<<1, "a">>}])
    /\ IsStronglyConnected([node |-> {}, edge |-> {<<1, "a">>}])
    /\ ~U!AreConnectedIn(1, 5, [node |-> {1, 2}, edge |-> {{1, "a"}}])
    /\ U!AreConnectedIn(2, 2, [node |-> {1, 2}, edge |-> {{1, "a"}}])
====
