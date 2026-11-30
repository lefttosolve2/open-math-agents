import OMAStatements.S_mo_389386
import Mathlib

open OMA.S_mo_389386 in
theorem OMA.solution : type_of% @OMA.S_mo_389386.main := by
  let x : Fin 2 → Fin 1 → ℝ := ![![1], ![2]]
  have hW : ∀ a : Fin 2 → ℝ, weighted x a 0 0 = a 0 + 4 * a 1 := by
    intro a
    simp [weighted, outer, Matrix.vecMulVec, Fin.sum_univ_two, x, Matrix.sum_apply]
    ring
  have htr : ∀ (a : Fin 2 → ℝ) (j : Fin 2),
      ((weighted x a)⁻¹ * outer (x j)).trace = (weighted x a)⁻¹ 0 0 * (x j 0) ^ 2 := by
    intro a j
    simp only [Matrix.trace_fin_one, Matrix.mul_apply, Fin.sum_univ_one, outer,
      Matrix.vecMulVec_apply]
    ring
  refine ⟨1, 2, x, by norm_num, by norm_num, ⟨![1 / 2, 1 / 2], ?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]
    norm_num
  · have hEq : weighted x ![1 / 2, 1 / 2] = (5 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hW]
      simp
      norm_num
    rw [hEq]
    exact Matrix.PosDef.one.smul (by norm_num)
  · rintro ⟨a, -, -, hpd, heq⟩
    have hunit : IsUnit (weighted x a).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
    have hinv := Matrix.nonsing_inv_mul (weighted x a) hunit
    have h00 : (weighted x a)⁻¹ 0 0 * weighted x a 0 0 = 1 := by
      have := congrFun (congrFun hinv 0) 0
      simpa [Matrix.mul_apply] using this
    have h01 := heq 0 1 (by decide)
    rw [htr, htr] at h01
    have hx0 : x 0 0 = 1 := rfl
    have hx1 : x 1 0 = 2 := rfl
    have hz : (weighted x a)⁻¹ 0 0 = 0 := by
      rw [hx0, hx1] at h01
      linarith
    rw [hz, zero_mul] at h00
    exact zero_ne_one h00
