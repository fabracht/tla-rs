---- MODULE proof_shapes ----
EXTENDS Naturals
CONSTANT N
VARIABLE x

ASSUME NAssumption == N \in Nat

Init == x = 0
Next == x' = (x + 1) % 3
vars == x
Spec == Init /\ [][Next]_vars
TypeOK == x \in 0..2

THEOREM NestedInduction ==
  ASSUME NEW P(_), P(0),
         ASSUME NEW n \in Nat, P(n) PROVE P(n+1)
  PROVE  \A n \in Nat : P(n)
OMITTED

LEMMA DoublyNested ==
  ASSUME NEW Q(_,_),
         ASSUME NEW m \in Nat,
                ASSUME NEW k \in Nat, Q(m, k) PROVE Q(m, k+1)
         PROVE  Q(m, 0)
  PROVE  TRUE
PROOF OBVIOUS

PROPOSITION Kinds ==
  ASSUME NEW CONSTANT c, NEW VARIABLE v, NEW STATE s, NEW ACTION a,
         NEW TEMPORAL t, CONSTANT d \in Nat, NEW e \in Nat
  PROVE  c = c
BY DEF TypeOK

COROLLARY TypeCorrect == Spec => []TypeOK
<1>1. Init => TypeOK
  BY DEFS Init, TypeOK
<1>a. TypeOK /\ [Next]_vars => TypeOK'
  <2> SUFFICES ASSUME TypeOK, [Next]_vars PROVE TypeOK'
    OBVIOUS
  <2> USE DEF TypeOK
  <2> HIDE DEF Next
  <2> DEFINE y == x + 1
             z == y + 1
  <2> InvLocal == x = x
  <2> TypeOKLocal(b) == b = b
  <2>1. CASE Next
    <3> HAVE x \in 0..2
    <3> PICK w \in 0..2 : w = x
      OBVIOUS
    <3> QED BY <2>1 DEF Next
  <2>2. CASE UNCHANGED vars
    BY <2>2
  <2>3. ASSUME NEW j \in Nat PROVE j = j
    OBVIOUS
  <2> QED BY ONLY <2>1, <2>2
<1>2. \A i \in Nat : i = i
  <2> TAKE i \in Nat
  <2> QED OBVIOUS
<1>3. \E i \in Nat : i = 0
  <2> WITNESS 0 \in Nat
  <2> QED OBVIOUS
<1> QED BY <1>1, <1>a DEF Spec

USE DEF TypeOK
HIDE DEF TypeOK

THEOREM Spec => []TypeOK
<1>1. Init => TypeOK
  BY DEF Init, TypeOK
<1>2. QED
  BY <1>1

ASSUME N > 0

THEOREM Last == ASSUME NEW S PROVE S = S
PROOF
<1> QED OBVIOUS

THEOREM Plus == TRUE
<+> TRUE
  <+> TRUE
    OBVIOUS
  <*> QED OBVIOUS
<*> QED OBVIOUS

Bounded == x < 3
====
