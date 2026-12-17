---- MODULE community_graphs_incomparable ----
EXTENDS Naturals, Graphs
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Connected == ~AreConnectedIn("a", 1, [node |-> {1, 2}, edge |-> {<<1, 2>>}])
====
