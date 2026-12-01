---- MODULE unicode_layout ----
EXTENDS Integers
VARIABLES x, y
vars ≜ ⟨x, y⟩
Init ≜ ∧ x = 0
       ∧ y = 0
Next ≜ ∨ ∧ x < 2
         ∧ x' = x + 1
         ∧ y' = y
       ∨ ∧ x = 2
         ∧ x' = 0
         ∧ y' = 1 - y
Spec ≜ Init ∧ □[Next]_vars ∧ WF_vars(Next)
Inv ≜ x ∈ 0‥2 ∧ y ∈ {0, 1}
Live ≜ □◇⟨Next⟩_vars
====
