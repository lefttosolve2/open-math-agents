import OMAStatements.S_mo_472437
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472437.main) := by
  intro h
  let a : Fin 2 → ℝ := ![0, 1]
  have hP : OMA.S_mo_472437.IsPreference (inferInstance : PartialOrder (Fin 2))
      (fun i j => Real.sigmoid (a i - a j)) := by
    refine ⟨fun i j => ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩, fun i j => ?_,
      fun i => by simp [Real.sigmoid_zero], fun i j hij => ?_, fun i j hij => ?_⟩
    · rw [← Real.sigmoid_neg, neg_sub]
    · have h0 : (1 / 2 : ℝ) = Real.sigmoid 0 := by rw [Real.sigmoid_zero]; norm_num
      rw [h0, Real.sigmoid_lt_iff]
      fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
    · have h0 : (1 / 2 : ℝ) = Real.sigmoid 0 := by rw [Real.sigmoid_zero]; norm_num
      rw [h0, Real.sigmoid_inj]
      fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  obtain ⟨c, hc, hle⟩ := h 2 inferInstance _ hP
  have := hle a
  simp [OMA.S_mo_472437.loss] at this
  linarith
