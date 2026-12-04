import OMAStatements.S_mo_335769
import Mathlib

open Polynomial

private lemma bl335769_full_ne {m : ℕ} (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    OMA.S_mo_335769.full B ≠ 0 := by
  intro h
  have h1 := congrArg (Polynomial.evalRingHom (0 : ℝ)) h
  rw [OMA.S_mo_335769.full, RingHom.map_det, map_zero] at h1
  have h2 : (Polynomial.evalRingHom (0 : ℝ)).mapMatrix
      ((1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ[X]) - (X : ℝ[X]) • B.map (C : ℝ →+* ℝ[X])) = 1 := by
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> simp
  rw [h2, Matrix.det_one] at h1
  exact one_ne_zero h1

private lemma bl335769_red_ne {n : ℕ} (A D : Matrix (Fin n) (Fin n) ℝ) :
    OMA.S_mo_335769.reduced A D ≠ 0 := by
  intro h
  have h1 := congrArg (Polynomial.evalRingHom (0 : ℝ)) h
  rw [OMA.S_mo_335769.reduced, RingHom.map_det, map_zero] at h1
  have h2 : (Polynomial.evalRingHom (0 : ℝ)).mapMatrix
      ((1 : Matrix (Fin n) (Fin n) ℝ[X]) - (X : ℝ[X]) • A.map (C : ℝ →+* ℝ[X]) +
        (X : ℝ[X]) ^ 2 • (D.map (C : ℝ →+* ℝ[X]) - 1)) = 1 := by
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> simp
  rw [h2, Matrix.det_one] at h1
  exact one_ne_zero h1

private lemma bl335769_fac (u : ℝ) (hu : u = 1 ∨ u = -1) :
    (1 - X ^ 2 : ℝ[X]) = (X - C u) * (-(X + C u)) := by
  rcases hu with rfl | rfl
  · simp only [map_one]; ring
  · simp only [map_neg, map_one]; ring

private lemma bl335769_ne (u : ℝ) (k : ℕ) :
    ((X - C u) ^ k * (-(X + C u)) ^ k : ℝ[X]) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero u))
    (pow_ne_zero _ (neg_ne_zero.mpr (X_add_C_ne_zero u)))

private lemma bl335769_pow (u : ℝ) (hu : u = 1 ∨ u = -1) (k : ℕ) :
    rootMultiplicity u ((1 - X ^ 2 : ℝ[X]) ^ k) = k := by
  rw [bl335769_fac u hu, mul_pow, rootMultiplicity_mul (bl335769_ne u k),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero]
  · simp
  · intro hr
    rw [IsRoot, eval_pow, eval_neg, eval_add, eval_X, eval_C] at hr
    have hu0 : u + u ≠ 0 := by rcases hu with rfl | rfl <;> norm_num
    exact pow_ne_zero k (neg_ne_zero.mpr hu0) hr

theorem OMA.solution : type_of% @OMA.S_mo_335769.main := by
  intro n m A D B h u hu
  have hP : ∀ k : ℕ, ((1 - X ^ 2 : ℝ[X]) ^ k) ≠ 0 := by
    intro k
    rw [bl335769_fac u hu, mul_pow]
    exact bl335769_ne u k
  have h1 := congrArg (rootMultiplicity u) h
  rw [rootMultiplicity_mul (mul_ne_zero (hP n) (bl335769_full_ne B)),
    rootMultiplicity_mul (mul_ne_zero (hP m) (bl335769_red_ne A D)),
    bl335769_pow u hu, bl335769_pow u hu] at h1
  exact h1
