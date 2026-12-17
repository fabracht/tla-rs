---- MODULE UndirectedGraphs ----
LOCAL INSTANCE Naturals
LOCAL INSTANCE Sequences

Path(G) == {p \in Seq(G.node) :
             /\ p # << >>
             /\ \A i \in 1..(Len(p)-1) : {p[i], p[i+1]} \in G.edge}

SimplePath(G) == {p \in Path(G) : \A i, j \in 1..Len(p) : p[i] = p[j] => i = j}

AreConnectedIn(m, n, G) == \E p \in Path(G) : (p[1] = m) /\ (p[Len(p)] = n)

ConnectedComponents(G) ==
    LET IsCC(S) == /\ S # {}
                   /\ \A m, n \in S : \E p \in Seq(S) :
                         /\ p # << >>
                         /\ p[1] = m /\ p[Len(p)] = n
                         /\ \A i \in 1..Len(p)-1 : {p[i], p[i+1]} \in G.edge
    IN  {S \in SUBSET G.node :
            /\ IsCC(S)
            /\ \A T \in SUBSET G.node : S \subseteq T /\ S # T => ~IsCC(T)}

IsStronglyConnected(G) == ConnectedComponents(G) = {G.node}
====
