import OMAStatements.S_mo_446022
import Mathlib

open OMA.S_mo_446022
open Real Matrix

private abbrev E := EuclideanSpace ℝ (Fin 1)

private lemma norm1 (x : E) : ‖x‖ = |x 0| := by
  simp [EuclideanSpace.norm_eq, Real.norm_eq_abs]
  rw [Real.sqrt_sq_eq_abs]

private lemma cosPD : IsPositiveDefinite (fun x : E => cos (π * ‖x‖)) := by
  intro n x
  let a := fun i => π * x i 0
  let c := fun i => cos (a i)
  let s := fun i => sin (a i)
  have he : (Matrix.of fun i j => cos (π * ‖x i - x j‖)) = vecMulVec c (star c) + vecMulVec s (star s) := by
    ext i j
    have hp : |π| = π := abs_of_pos Real.pi_pos
    simp only [of_apply, norm1]
    change cos (π * |x i 0 - x j 0|) = c i * star (c j) + s i * star (s j)
    rw [← hp, ← abs_mul, Real.cos_abs, mul_sub, Real.cos_sub]
    simp [c, s, a]
  rw [he]
  exact (posSemidef_vecMulVec_self_star c).add (posSemidef_vecMulVec_self_star s)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446022.main) := by
  intro h
  have H := h 1 (by decide) (fun t => cos (π * t)) (1/2) (by norm_num) (by norm_num) (by fun_prop) cosPD
  let v : Fin 3 → ℝ := ![0,1,2]
  let x : Fin 3 → E := fun i => EuclideanSpace.single 0 (v i)
  have hq := (H 3 x).dotProduct_mulVec_nonneg (![1,2,1] : Fin 3 → ℝ)
  have hn (i j : Fin 3) : ‖x i - x j‖ = |v i - v j| := by
    rw [norm1]
    simp [x]
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hn] at hq
  dsimp [v] at hq
  norm_num at hq
  have hlt : (2:ℝ) ^ (1/2:ℝ) < 2 := by
    simpa using (Real.rpow_lt_rpow_of_exponent_lt (x := 2) (y := 1/2) (z := 1) (by norm_num) (by norm_num))
  have hp : 0 < π * (2:ℝ) ^ (1/2:ℝ) := by positivity
  have hh := Real.cos_eq_one_iff_of_lt_of_lt (x := π * (2:ℝ) ^ (1/2:ℝ)) (by linarith [Real.pi_pos]) (by nlinarith [mul_lt_mul_of_pos_left hlt Real.pi_pos])
  have hc := Real.cos_le_one (π * (2:ℝ) ^ (1/2:ℝ))
  have hclt : cos (π * (2:ℝ) ^ (1/2:ℝ)) < 1 := by
    rcases lt_or_eq_of_le hc with hlt' | heq
    · exact hlt'
    · exfalso
      have hz := hh.mp heq
      linarith
  nlinarith [hq, hclt]
