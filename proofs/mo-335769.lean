import OMAStatements.S_mo_335769
import Mathlib

namespace X335769
open Polynomial Matrix

theorem L (k : ℕ) (F : ℝ[X]) (hF : F ≠ 0) (u : ℝ) (hu : u = 1 ∨ u = -1) :
    rootMultiplicity u ((1 - X ^ 2) ^ k * F) = k + rootMultiplicity u F := by
  have hq : (-(X + C u) : ℝ[X]) ≠ 0 := neg_ne_zero.mpr (X_add_C_ne_zero u)
  have e1 : (1 : ℝ[X]) - X ^ 2 = (-(X + C u)) * (X - C u) := by
    rcases hu with rfl | rfl
    · simp only [map_one]; ring
    · simp only [map_neg, map_one]; ring
  have e : ((1 : ℝ[X]) - X ^ 2) ^ k * F = (F * (-(X + C u)) ^ k) * (X - C u) ^ k := by
    rw [e1, mul_pow]; ring
  have hne : F * (-(X + C u)) ^ k ≠ 0 := mul_ne_zero hF (pow_ne_zero _ hq)
  rw [e, rootMultiplicity_mul_X_sub_C_pow hne, rootMultiplicity_mul hne,
    rootMultiplicity_eq_zero (p := (-(X + C u)) ^ k)]
  · omega
  · intro h
    rw [IsRoot, eval_pow, eval_neg, eval_add, eval_X, eval_C] at h
    rcases hu with rfl | rfl <;> norm_num at h

end X335769

open X335769 Polynomial Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_335769.main := by
  intro n m A D B h u hu
  have hf : OMA.S_mo_335769.full B ≠ 0 := by
    intro h0
    have := congrArg (eval 0) h0
    simp [OMA.S_mo_335769.full, eval_det] at this
  have hr : OMA.S_mo_335769.reduced A D ≠ 0 := by
    intro h0
    have := congrArg (eval 0) h0
    have hm : ((1 : Matrix (Fin n) (Fin n) ℝ[X]) - (X : ℝ[X]) • A.map C +
        (X : ℝ[X]) ^ 2 • (D.map C - 1)).map (eval 0) = 1 := by
      ext i j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    have key : eval 0 (OMA.S_mo_335769.reduced A D) = 1 := by
      rw [OMA.S_mo_335769.reduced, ← Polynomial.coe_evalRingHom, RingHom.map_det,
        RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom, hm, det_one]
    rw [h0, eval_zero] at key
    exact zero_ne_one key
  have := congrArg (rootMultiplicity u) h
  rw [L n _ hf u hu, L m _ hr u hu] at this
  exact this
