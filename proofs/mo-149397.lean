import OMAStatements.S_mo_149397
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_149397.main := by
  intro n hn X t ht
  by_contra h
  push_neg at h
  have hsum : ∑ i : Fin n, X i < ∑ _i : Fin n, t := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    · intro i _; exact h i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ hn'] at ht
  linarith
