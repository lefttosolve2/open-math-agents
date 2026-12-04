import OMAReductions.R_Erdos101_erdos_101_R54
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `Erdos101.erdos_101.R54.H1`

Proves the Leibniz polar moment-of-inertia identity, exact collinear four-point variance formula,
and strict radial concentration floor along any affine line `L` containing `p₀ ≠ p₃` with
`p₁ = lineMap p₀ p₃ r₁`, `p₂ = lineMap p₀ p₃ r₂`, `r₁ < r₂`, and centroid
`g = lineMap p₀ p₃ ((1 + r₁ + r₂) / 4)`.
-/

private lemma lineMap_coord (A B : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap A B t i = (1 - t) * A i + t * B i := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R54.H1 := by
  intro _ _ _ L _ p₀ p₁ p₂ p₃ r₁ r₂ hp₀₃ hr₁₂ hp₀ hp₃ hp₁ hp₂
  dsimp only
  set g := AffineMap.lineMap p₀ p₃ ((1 + r₁ + r₂) / 4)
  have hg0 : g 0 = (1 - (1 + r₁ + r₂) / 4) * p₀ 0 + ((1 + r₁ + r₂) / 4) * p₃ 0 :=
    lineMap_coord p₀ p₃ _ 0
  have hg1 : g 1 = (1 - (1 + r₁ + r₂) / 4) * p₀ 1 + ((1 + r₁ + r₂) / 4) * p₃ 1 :=
    lineMap_coord p₀ p₃ _ 1
  have hp₁0 : p₁ 0 = (1 - r₁) * p₀ 0 + r₁ * p₃ 0 := by rw [hp₁, lineMap_coord]
  have hp₁1 : p₁ 1 = (1 - r₁) * p₀ 1 + r₁ * p₃ 1 := by rw [hp₁, lineMap_coord]
  have hp₂0 : p₂ 0 = (1 - r₂) * p₀ 0 + r₂ * p₃ 0 := by rw [hp₂, lineMap_coord]
  have hp₂1 : p₂ 1 = (1 - r₂) * p₀ 1 + r₂ * p₃ 1 := by rw [hp₂, lineMap_coord]
  have hvar :
      4 * (((p₀ 0 - g 0) ^ 2 + (p₀ 1 - g 1) ^ 2) +
        ((p₁ 0 - g 0) ^ 2 + (p₁ 1 - g 1) ^ 2) +
        ((p₂ 0 - g 0) ^ 2 + (p₂ 1 - g 1) ^ 2) +
        ((p₃ 0 - g 0) ^ 2 + (p₃ 1 - g 1) ^ 2)) =
        (2 + (r₁ + r₂ - 1) ^ 2 + 2 * (r₁ - r₂) ^ 2) *
          ((p₃ 0 - p₀ 0) ^ 2 + (p₃ 1 - p₀ 1) ^ 2) := by
    rw [hg0, hg1, hp₁0, hp₁1, hp₂0, hp₂1]
    ring
  have hDpos : 0 < (p₃ 0 - p₀ 0) ^ 2 + (p₃ 1 - p₀ 1) ^ 2 := by
    by_contra hle
    have hzero : (p₃ 0 - p₀ 0) ^ 2 + (p₃ 1 - p₀ 1) ^ 2 = 0 :=
      le_antisymm (not_lt.mp hle) (by positivity)
    have hxsq : (p₃ 0 - p₀ 0) ^ 2 = 0 := by linarith [sq_nonneg (p₃ 0 - p₀ 0), sq_nonneg (p₃ 1 - p₀ 1)]
    have hysq : (p₃ 1 - p₀ 1) ^ 2 = 0 := by linarith [sq_nonneg (p₃ 0 - p₀ 0), sq_nonneg (p₃ 1 - p₀ 1)]
    have hx : p₀ 0 = p₃ 0 := (sub_eq_zero.mp (sq_eq_zero_iff.mp hxsq)).symm
    have hy : p₀ 1 = p₃ 1 := (sub_eq_zero.mp (sq_eq_zero_iff.mp hysq)).symm
    apply hp₀₃
    ext i
    fin_cases i
    · exact hx
    · exact hy
  refine ⟨AffineMap.lineMap_mem _ hp₀ hp₃, ?_, ?_, hvar, fun Q => ?_⟩
  · rw [hg0, hp₁0, hp₂0]
    ring
  · rw [hg1, hp₁1, hp₂1]
    ring
  · have hleibniz :
        ((Q 0 - p₀ 0) ^ 2 + (Q 1 - p₀ 1) ^ 2) +
          ((Q 0 - p₁ 0) ^ 2 + (Q 1 - p₁ 1) ^ 2) +
          ((Q 0 - p₂ 0) ^ 2 + (Q 1 - p₂ 1) ^ 2) +
          ((Q 0 - p₃ 0) ^ 2 + (Q 1 - p₃ 1) ^ 2) =
          4 * ((Q 0 - g 0) ^ 2 + (Q 1 - g 1) ^ 2) +
            (((p₀ 0 - g 0) ^ 2 + (p₀ 1 - g 1) ^ 2) +
              ((p₁ 0 - g 0) ^ 2 + (p₁ 1 - g 1) ^ 2) +
              ((p₂ 0 - g 0) ^ 2 + (p₂ 1 - g 1) ^ 2) +
              ((p₃ 0 - g 0) ^ 2 + (p₃ 1 - g 1) ^ 2)) := by
      rw [hg0, hg1, hp₁0, hp₁1, hp₂0, hp₂1]
      ring
    refine ⟨hleibniz, ?_⟩
    have hcoeff : 0 < (r₁ + r₂ - 1) ^ 2 + 2 * (r₁ - r₂) ^ 2 := by
      linarith [sq_nonneg (r₁ + r₂ - 1), sq_pos_of_ne_zero (sub_ne_zero.mpr hr₁₂.ne)]
    have hexcess :
        0 < ((r₁ + r₂ - 1) ^ 2 + 2 * (r₁ - r₂) ^ 2) *
          ((p₃ 0 - p₀ 0) ^ 2 + (p₃ 1 - p₀ 1) ^ 2) :=
      mul_pos hcoeff hDpos
    have hvar' :
        4 * (((p₀ 0 - g 0) ^ 2 + (p₀ 1 - g 1) ^ 2) +
          ((p₁ 0 - g 0) ^ 2 + (p₁ 1 - g 1) ^ 2) +
          ((p₂ 0 - g 0) ^ 2 + (p₂ 1 - g 1) ^ 2) +
          ((p₃ 0 - g 0) ^ 2 + (p₃ 1 - g 1) ^ 2)) =
          2 * ((p₃ 0 - p₀ 0) ^ 2 + (p₃ 1 - p₀ 1) ^ 2) +
            ((r₁ + r₂ - 1) ^ 2 + 2 * (r₁ - r₂) ^ 2) *
              ((p₃ 0 - p₀ 0) ^ 2 + (p₃ 1 - p₀ 1) ^ 2) := by
      rw [hvar]
      ring
    linarith
