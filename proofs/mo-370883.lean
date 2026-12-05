import OMAStatements.S_mo_370883
import Mathlib

/-!
# Proof of the plane of traceless symmetric 3x3 matrices with distinct eigenvalues (`mo-370883`)

We take the 2-dimensional subspace `L` of matrices `planeMatrix a b` with diagonal
`(a, -a, 0)` and third row/column `(b, b, 0)`. Every such matrix is symmetric and
traceless, and has characteristic polynomial `X * (X^2 - (a^2 + 2 * b^2))`, giving three
distinct real eigenvalues `-√(a^2 + 2 * b^2) < 0 < √(a^2 + 2 * b^2)` when `(a, b) ≠ (0, 0)`.
-/

namespace OMA.P_mo_370883

open Polynomial

private def planeMatrix (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => a
    | 0, 2 => b
    | 1, 1 => -a
    | 1, 2 => b
    | 2, 0 => b
    | 2, 1 => b
    | _, _ => 0

private def spanMap : (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun v := planeMatrix (v 0) (v 1)
  map_add' v w := by
    ext i j
    (fin_cases i <;> fin_cases j <;> simp [planeMatrix]); ring
  map_smul' c v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [planeMatrix]

private lemma spanMap_injective : Function.Injective spanMap := by
  intro v w h
  have h0 : (spanMap v) 0 0 = (spanMap w) 0 0 := congrArg (fun M => M 0 0) h
  have h1 : (spanMap v) 0 2 = (spanMap w) 0 2 := congrArg (fun M => M 0 2) h
  dsimp [spanMap, planeMatrix] at h0 h1
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma planeMatrix_isSymm (a b : ℝ) : (planeMatrix a b).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeMatrix]

private lemma planeMatrix_trace (a b : ℝ) : (planeMatrix a b).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_three, planeMatrix]

private lemma planeMatrix_charpoly (a b : ℝ) :
    (planeMatrix a b).charpoly = X ^ 3 - C (a ^ 2 + 2 * b ^ 2) * X := by
  dsimp [Matrix.charpoly]
  rw [Matrix.det_fin_three]
  simp [Matrix.charmatrix, planeMatrix]
  rw [map_ofNat]
  ring

private lemma solve_main :
    ∃ L : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ), Module.finrank ℝ L = 2 ∧
      (∀ A ∈ L, A.IsSymm ∧ A.trace = 0) ∧
      ∀ A ∈ L, A ≠ 0 → ∃ l₁ l₂ l₃ : ℝ, l₁ < l₂ ∧ l₂ < l₃ ∧
        A.charpoly = (X - C l₁) * (X - C l₂) * (X - C l₃) := by
  let L : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) := LinearMap.range spanMap
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] L := LinearEquiv.ofInjective spanMap spanMap_injective
  refine ⟨L, ?_, ?_, ?_⟩
  · rw [← e.finrank_eq, Module.finrank_fin_fun]
  · rintro A ⟨v, rfl⟩
    exact ⟨planeMatrix_isSymm (v 0) (v 1), planeMatrix_trace (v 0) (v 1)⟩
  · rintro A ⟨v, rfl⟩ hne
    have hv : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hne
      ext i j
      fin_cases i <;> fin_cases j <;> simp [spanMap, planeMatrix, h.1, h.2]
    have hpos : 0 < v 0 ^ 2 + 2 * v 1 ^ 2 := by
      rcases hv with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
      · nlinarith [sq_nonneg (v 0), sq_pos_of_ne_zero h1]
    let r : ℝ := Real.sqrt (v 0 ^ 2 + 2 * v 1 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = v 0 ^ 2 + 2 * v 1 ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    refine ⟨-r, 0, r, by linarith, hr_pos, ?_⟩
    dsimp [spanMap]
    rw [planeMatrix_charpoly]
    have hC : C (v 0 ^ 2 + 2 * v 1 ^ 2) = (C r) ^ 2 := by
      rw [← hr_sq, map_pow]
    rw [hC]
    simp only [map_neg, map_zero, sub_neg_eq_add, sub_zero]
    ring

end OMA.P_mo_370883

theorem OMA.solution : type_of% @OMA.S_mo_370883.main :=
  OMA.P_mo_370883.solve_main
