import OMAStatements.S_mo_282979
import Mathlib

open OMA.S_mo_282979 in
theorem OMA.rowCombo_smul' {m n : ℕ} (A : Fin m → Fin n → Bool) (t : ℝ) (c : Fin m → ℝ)
    (j : Fin n) : rowCombo A (t • c) j = t * rowCombo A c j := by
  unfold rowCombo
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

open OMA.S_mo_282979 in
theorem OMA.solution : type_of% @OMA.S_mo_282979.main := by
  intro m n A S
  constructor
  · rintro ⟨c, hnn, hiff⟩
    by_cases hne : S.Nonempty
    · set μ := S.inf' hne (rowCombo A c) with hμdef
      have hμ : 0 < μ := (Finset.lt_inf'_iff hne).2
        (fun j hj => lt_of_le_of_ne (hnn j) (Ne.symm ((hiff j).2 hj)))
      refine ⟨μ⁻¹ • c, ?_, ?_⟩
      · intro j hj
        rw [OMA.rowCombo_smul']
        have h1 : μ ≤ rowCombo A c j := Finset.inf'_le _ hj
        rw [inv_mul_eq_div, le_div_iff₀ hμ]
        linarith
      · intro j hj
        rw [OMA.rowCombo_smul']
        have h0 : rowCombo A c j = 0 := by
          by_contra h
          exact hj ((hiff j).1 h)
        rw [h0, mul_zero]
    · refine ⟨c, ?_, ?_⟩
      · intro j hj
        exact absurd ⟨j, hj⟩ hne
      · intro j hj
        by_contra h
        exact hj ((hiff j).1 h)
  · rintro ⟨c, h1, h0⟩
    refine ⟨c, ?_, ?_⟩
    · intro j
      by_cases hj : j ∈ S
      · linarith [h1 j hj]
      · rw [h0 j hj]
    · intro j
      constructor
      · intro h
        by_contra hj
        exact h (h0 j hj)
      · intro hj
        have := h1 j hj
        intro h
        linarith
