import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H2_R2

-- Step Erdos687.erdos_687.parts.iii.R3.H2.R2.H1: hypothesis H1 of reduction Erdos687.erdos_687.parts.iii.R3.H2.R2
-- Credit: @xiehaifeng717-ui
-- H1 := ∀ M : ℕ, 1≤M → ∃ W : ℕ, 0<W ∧ ∃ X : ℕ, ∀ x≥X, ∀ s : ℕ,     (∀ p∈primesLE x, M*p≤x → p∣s) → ∃ q∈primesLE (W*x), x<q ∧ (s+q).Coprime (primorial x)

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R2.H1 :=
  OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R2.near_center

