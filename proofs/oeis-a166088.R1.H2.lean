import OMAReductions.R_oeis_a166088_R1

-- Step oeis-a166088.R1.H2: hypothesis H2 of reduction oeis-a166088.R1
-- Credit: @mihaisolomon
-- H2 := ∀ k : ℕ, (k = 29 ∨ k = 37 ∨ k = 41 ∨ k = 65 ∨ k = 73 ∨ k = 97 ∨ k = 177 ∨ k = 193) → (Odd k ∧ _root_.OMA.S_oeis_a166088.zeroCount k = 8)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a166088_R1.H2 := by
  intro k hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, ?_⟩ <;> decide +kernel
