---- MODULE TypeInvariant ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS D, NoVal
VARIABLES a,b,c,d,e,f,g
Init == a=[i \in D |-> 0] /\ b=[x|->1,y|->-1] /\ c = <<>> /\ d = <<1,2>> /\ e={} /\ f=NoVal /\ g \in {1,2}
Next == a[1] < 150 /\ a'=[i \in D |-> a[i]+50] /\ b'=[b EXCEPT !.x=@+200] /\ c'=Append(c,a[1]) /\ d' = <<d[2],d[1]+200>> /\ e'=e \cup {a[1]} /\ f' \in {NoVal, 5} /\ UNCHANGED g
TypeOK == /\ a \in [D -> Nat] /\ b \in [x : Nat, y : Int] /\ c \in Seq(Nat) /\ d \in Nat \X Nat /\ e \in SUBSET Nat /\ e \subseteq Nat /\ f \in Nat \cup {NoVal} /\ g \in Nat \ {0}
  /\ <<a,b,c>> \in [D -> Nat] \X [x : Nat, y : Int] \X Seq(Int) /\ DOMAIN a = D /\ IsFiniteSet(e)
====
