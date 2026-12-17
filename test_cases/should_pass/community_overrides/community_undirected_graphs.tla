---- MODULE community_undirected_graphs ----
EXTENDS Naturals, FiniteSets, Sequences, UndirectedGraphs
VARIABLE g

Nodes == {1, 2, 3}
Candidates == [node : {Nodes}, edge : SUBSET {{1, 2}, {2, 3}, {3}, {1}, {3, 5}, {1, 2, 3}}]

Bounded(G) == UNION {[1..k -> G.node] : k \in 1..Cardinality(G.node)}
Walks(G) == {p \in Bounded(G) : \A i \in 1..(Len(p) - 1) : {p[i], p[i + 1]} \in G.edge}
Reaches(G, m, n) == \E p \in Walks(G) : p[1] = m /\ p[Len(p)] = n

Init == g \in {G \in Candidates : ~IsStronglyConnected(G)}
Next == UNCHANGED g

Agrees ==
    /\ SimplePath(g) = {p \in Walks(g) : \A i, j \in 1..Len(p) : p[i] = p[j] => i = j}
    /\ \A m, n \in Nodes \cup {5} : AreConnectedIn(m, n, g) <=> Reaches(g, m, n)
    /\ ConnectedComponents(g) = {{n \in Nodes : Reaches(g, m, n)} : m \in Nodes}
    /\ ConnectedComponents([node |-> {}, edge |-> {}]) = {}
====
