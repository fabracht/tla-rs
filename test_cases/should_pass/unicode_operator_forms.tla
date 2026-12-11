---- MODULE unicode_operator_forms ----
EXTENDS Integers, Sequences
VARIABLE x
Two ≜ 6 ÷ 3
a ≺ b ≜ a < b
Init ≜ x = 0
Next ≜ x' = (x + 1) % 3
Spec ≜ Init ∧ [][Next]_x ∧ WF_x(Next)
Inv ≜ ⟨Two⟩ ∘ ⟨x⟩ = <<2, x>> ∧ (x ≺ 3 ⇔ TRUE) ∧ Two = 2
Live ≜ (x = 0) ↝ (x = 2)
====
