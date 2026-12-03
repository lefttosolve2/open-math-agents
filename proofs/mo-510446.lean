import OMAStatements.S_mo_510446
import Mathlib

open OMA.S_mo_510446

theorem OMA.solution : type_of% @OMA.S_mo_510446.main := by
  intro U hU_mem
  have hU : U * U.conjTranspose = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hentry : ∀ i j : Fin 2,
      (trunc U * (trunc U).conjTranspose) i j +
        U (Fin.castSucc i) 2 * star (U (Fin.castSucc j) 2) =
      if i = j then 1 else 0 := by
    intro i j
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M (Fin.castSucc i) (Fin.castSucc j)) hU
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] at hij
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [trunc, Matrix.conjTranspose_apply, Fin.castSucc_inj] at hij ⊢
    exact hij
  have hmul : ∀ (v : Fin 2 → ℂ) (i : Fin 2),
      star (U 0 2) * v 0 + star (U 1 2) * v 1 = 0 →
      (trunc U * (trunc U).conjTranspose).mulVec v i = v i := by
    intro v i horth
    fin_cases i
    · change (trunc U * (trunc U).conjTranspose).mulVec v 0 = v 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h0 := hentry 0 0
      have h1 := hentry 0 1
      simp only [Fin.castSucc_zero, Fin.castSucc_one, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide] at h0 h1
      linear_combination v 0 * h0 + v 1 * h1 - U 0 2 * horth
    · change (trunc U * (trunc U).conjTranspose).mulVec v 1 = v 1
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h0 := hentry 1 0
      have h1 := hentry 1 1
      simp only [Fin.castSucc_zero, Fin.castSucc_one, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide] at h0 h1
      linear_combination v 0 * h0 + v 1 * h1 - U 1 2 * horth
  by_cases hc : U 0 2 = 0 ∧ U 1 2 = 0
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro h0
      have := congrFun h0 0
      simp at this
    · ext i
      apply hmul
      simp [hc.1, hc.2]
  · refine ⟨![star (U 1 2), -star (U 0 2)], ?_, ?_⟩
    · intro h0
      apply hc
      have h00 := congrFun h0 0
      have h01 := congrFun h0 1
      simp at h00 h01
      exact ⟨h01, h00⟩
    · ext i
      apply hmul
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
