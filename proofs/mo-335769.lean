import OMAStatements.S_mo_335769
import Mathlib

open Matrix Polynomial OMA.S_mo_335769

theorem OMA.solution : type_of% @OMA.S_mo_335769.main := by
  intro n m A D B h u hu
  let q : ℝ[X] := 1 - X ^ 2
  have hq : q ≠ 0 := by
    intro hz
    have := congrArg (eval 0) hz
    norm_num [q] at this
  have mapX {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ[X]) :
      ((X : ℝ[X]) • M).map (eval 0) = 0 := by
    ext i j
    simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  have mapXsq {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ[X]) :
      ((X : ℝ[X]) ^ 2 • M).map (eval 0) = 0 := by
    ext i j
    simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  have hfull : full B ≠ 0 := by
    intro hz
    have e := congrArg (evalRingHom (0 : ℝ)) hz
    rw [map_zero] at e
    simp [full, RingHom.map_det, Matrix.map_sub, mapX] at e
  have hred : reduced A D ≠ 0 := by
    intro hz
    have e := congrArg (evalRingHom (0 : ℝ)) hz
    rw [map_zero] at e
    simp [reduced, RingHom.map_det, Matrix.map_add, Matrix.map_sub, mapX, mapXsq] at e
  have hqroot : rootMultiplicity u q = 1 := by
    have hfactor : q = (C (-1) * (X - C 1)) * (X - C (-1)) := by
      simp [q]
      ring
    have hc : (C (-1) : ℝ[X]) ≠ 0 := by simp
    have hp : (X - C (1 : ℝ)) ≠ 0 := X_sub_C_ne_zero 1
    have hm : (X - C (-1 : ℝ)) ≠ 0 := X_sub_C_ne_zero (-1)
    have hcroot : rootMultiplicity u (C (-1) : ℝ[X]) = 0 := by
      apply rootMultiplicity_eq_zero
      simp [IsRoot]
    rw [hfactor, rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hc hp) hm),
      rootMultiplicity_mul (mul_ne_zero hc hp), hcroot, zero_add]
    simp only [rootMultiplicity_X_sub_C]
    rcases hu with rfl | rfl <;> norm_num
  have hpow (k : ℕ) : rootMultiplicity u (q ^ k) = k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hq) hq), ih, hqroot]
  change q ^ n * full B = q ^ m * reduced A D at h
  have e := congrArg (rootMultiplicity u) h
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hq) hfull),
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m hq) hred), hpow, hpow] at e
  exact e
