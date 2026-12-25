---- MODULE FilterOverBranch ----
EXTENDS Integers
VARIABLE x
Pairs == IF x >= 0 THEN {1} \X {1, 2} ELSE {<<1, 1>>}
C0 == x >= 0
C1 == 0 \in {s \in Int \cap (IF C0 THEN {0, 1} ELSE Nat) : s >= 0}
C2 == 0 \in {s \in Int \cap (IF C1 THEN {0, 1} ELSE Nat) : s >= 0}
C3 == 0 \in {s \in Int \cap (IF C2 THEN {0, 1} ELSE Nat) : s >= 0}
C4 == 0 \in {s \in Int \cap (IF C3 THEN {0, 1} ELSE Nat) : s >= 0}
C5 == 0 \in {s \in Int \cap (IF C4 THEN {0, 1} ELSE Nat) : s >= 0}
C6 == 0 \in {s \in Int \cap (IF C5 THEN {0, 1} ELSE Nat) : s >= 0}
C7 == 0 \in {s \in Int \cap (IF C6 THEN {0, 1} ELSE Nat) : s >= 0}
C8 == 0 \in {s \in Int \cap (IF C7 THEN {0, 1} ELSE Nat) : s >= 0}
C9 == 0 \in {s \in Int \cap (IF C8 THEN {0, 1} ELSE Nat) : s >= 0}
C10 == 0 \in {s \in Int \cap (IF C9 THEN {0, 1} ELSE Nat) : s >= 0}
C11 == 0 \in {s \in Int \cap (IF C10 THEN {0, 1} ELSE Nat) : s >= 0}
C12 == 0 \in {s \in Int \cap (IF C11 THEN {0, 1} ELSE Nat) : s >= 0}
C13 == 0 \in {s \in Int \cap (IF C12 THEN {0, 1} ELSE Nat) : s >= 0}
C14 == 0 \in {s \in Int \cap (IF C13 THEN {0, 1} ELSE Nat) : s >= 0}
C15 == 0 \in {s \in Int \cap (IF C14 THEN {0, 1} ELSE Nat) : s >= 0}
C16 == 0 \in {s \in Int \cap (IF C15 THEN {0, 1} ELSE Nat) : s >= 0}
C17 == 0 \in {s \in Int \cap (IF C16 THEN {0, 1} ELSE Nat) : s >= 0}
C18 == 0 \in {s \in Int \cap (IF C17 THEN {0, 1} ELSE Nat) : s >= 0}
C19 == 0 \in {s \in Int \cap (IF C18 THEN {0, 1} ELSE Nat) : s >= 0}
C20 == 0 \in {s \in Int \cap (IF C19 THEN {0, 1} ELSE Nat) : s >= 0}
C21 == 0 \in {s \in Int \cap (IF C20 THEN {0, 1} ELSE Nat) : s >= 0}
C22 == 0 \in {s \in Int \cap (IF C21 THEN {0, 1} ELSE Nat) : s >= 0}
C23 == 0 \in {s \in Int \cap (IF C22 THEN {0, 1} ELSE Nat) : s >= 0}
C24 == 0 \in {s \in Int \cap (IF C23 THEN {0, 1} ELSE Nat) : s >= 0}
Init == x = 0
Next == x' = 1 - x
Inv == /\ <<1, 1>> \in {s \in IF x >= 0 THEN {1} \X {1, 2} ELSE {<<1, 1>>} : 1 \div (2 - s[2]) = 1}
       /\ <<1, 1>> \in {s \in Pairs : 1 \div (2 - s[2]) = 1}
       /\ <<1, 1>> \in {s \in Pairs \cap (IF x < 0 THEN {<<1, 1>>} ELSE {1} \X {1, 2}) : 1 \div (2 - s[2]) = 1}
       /\ C24
====
