---- MODULE community_graphs ----
EXTENDS Naturals, FiniteSets, Sequences, Graphs
VARIABLE g

Nodes == {1, 2, 3}
Candidates == [node : {Nodes}, edge : SUBSET {<<1, 2>>, <<2, 3>>, <<3, 1>>, <<2, 1>>, <<3, 4>>, <<1, 2, 3>>}]

Bounded(G) == UNION {[1..k -> G.node] : k \in 1..Cardinality(G.node)}
Walks(G) == {p \in Bounded(G) : \A i \in 1..(Len(p) - 1) : <<p[i], p[i + 1]>> \in G.edge}
Reaches(G, m, n) == \E p \in Walks(G) : p[1] = m /\ p[Len(p)] = n

User == INSTANCE community_user_graphs

Init == g \in Candidates
Next == UNCHANGED g

Agrees ==
    /\ SimplePath(g) = {p \in Walks(g) : \A i, j \in 1..Len(p) : p[i] = p[j] => i = j}
    /\ \A m, n \in Nodes \cup {4} : AreConnectedIn(m, n, g) <=> Reaches(g, m, n)
    /\ IsStronglyConnected(g) <=> \A m, n \in Nodes : Reaches(g, m, n)
    /\ IsStronglyConnected([node |-> {}, edge |-> {}])
    /\ ~User!AreConnectedIn(1, 2, [node |-> {1, 2}, edge |-> {<<1, 2>>}])
====
