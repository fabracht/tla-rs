---- MODULE FilterOverListedBranches ----
EXTENDS Integers
VARIABLE x
C0 == x >= 0
C1 == 0 \in {s \in {0, 1} \cap (IF C0 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C2 == 0 \in {s \in {0, 1} \cap (IF C1 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C3 == 0 \in {s \in {0, 1} \cap (IF C2 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C4 == 0 \in {s \in {0, 1} \cap (IF C3 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C5 == 0 \in {s \in {0, 1} \cap (IF C4 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C6 == 0 \in {s \in {0, 1} \cap (IF C5 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C7 == 0 \in {s \in {0, 1} \cap (IF C6 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C8 == 0 \in {s \in {0, 1} \cap (IF C7 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C9 == 0 \in {s \in {0, 1} \cap (IF C8 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C10 == 0 \in {s \in {0, 1} \cap (IF C9 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C11 == 0 \in {s \in {0, 1} \cap (IF C10 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C12 == 0 \in {s \in {0, 1} \cap (IF C11 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C13 == 0 \in {s \in {0, 1} \cap (IF C12 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C14 == 0 \in {s \in {0, 1} \cap (IF C13 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C15 == 0 \in {s \in {0, 1} \cap (IF C14 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C16 == 0 \in {s \in {0, 1} \cap (IF C15 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C17 == 0 \in {s \in {0, 1} \cap (IF C16 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C18 == 0 \in {s \in {0, 1} \cap (IF C17 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C19 == 0 \in {s \in {0, 1} \cap (IF C18 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C20 == 0 \in {s \in {0, 1} \cap (IF C19 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C21 == 0 \in {s \in {0, 1} \cap (IF C20 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C22 == 0 \in {s \in {0, 1} \cap (IF C21 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C23 == 0 \in {s \in {0, 1} \cap (IF C22 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
C24 == 0 \in {s \in {0, 1} \cap (IF C23 THEN {0, 1} \cap Nat ELSE {0}) : s >= 0}
Init == x = 0
Next == x' = 1 - x
Inv == C24
====
