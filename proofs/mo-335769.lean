import OMAStatements.S_mo_335769

namespace OMA.P_mo_335769

open Matrix Polynomial OMA.S_mo_335769

private lemma full_ne_zero {m : ℕ} (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    full B ≠ 0 := by
  intro h0
  have hev : (full B).eval 0 = 1 := by
    unfold full
    change (Polynomial.evalRingHom (0 : ℝ)) _ = 1
    rw [RingHom.map_det]
    have hM : (RingHom.mapMatrix (Polynomial.evalRingHom (0 : ℝ)))
        ((1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ[X]) -
          (X : ℝ[X]) • B.map (C : ℝ →+* ℝ[X])) = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [hM, Matrix.det_one]
  rw [h0, eval_zero] at hev
  exact zero_ne_one hev

private lemma reduced_ne_zero {n : ℕ} (A D : Matrix (Fin n) (Fin n) ℝ) :
    reduced A D ≠ 0 := by
  intro h0
  have hev : (reduced A D).eval 0 = 1 := by
    unfold reduced
    change (Polynomial.evalRingHom (0 : ℝ)) _ = 1
    rw [RingHom.map_det]
    have hM : (RingHom.mapMatrix (Polynomial.evalRingHom (0 : ℝ)))
        ((1 : Matrix (Fin n) (Fin n) ℝ[X]) -
          (X : ℝ[X]) • A.map (C : ℝ →+* ℝ[X]) +
          (X : ℝ[X]) ^ 2 • (D.map (C : ℝ →+* ℝ[X]) - 1)) = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [hM, Matrix.det_one]
  rw [h0, eval_zero] at hev
  exact zero_ne_one hev

private lemma rootMult_pow {p : ℝ[X]} (hp : p ≠ 0) (u : ℝ) (k : ℕ) :
    rootMultiplicity u (p ^ k) = k * rootMultiplicity u p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hp) hp), ih]
    ring

private lemma one_sub_X_sq_ne_zero : (1 - (X : ℝ[X]) ^ 2) ≠ 0 := by
  intro h0
  have h := congrArg (eval (0 : ℝ)) h0
  simp at h

private lemma rootMult_one_sub_X_sq {u : ℝ} (hu : u = 1 ∨ u = -1) :
    rootMultiplicity u (1 - (X : ℝ[X]) ^ 2) = 1 := by
  have hfac : (1 - (X : ℝ[X]) ^ 2) = C (-1) * ((X - C 1) * (X - C (-1))) := by
    simp only [map_neg, map_one]
    ring
  rw [hfac]
  have hne : ((X - C (1 : ℝ)) * (X - C (-1 : ℝ))) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero (-1))
  have hCne : (C (-1 : ℝ) : ℝ[X]) ≠ 0 := by simp
  rw [rootMultiplicity_mul (mul_ne_zero hCne hne), rootMultiplicity_mul hne]
  have hC0 : rootMultiplicity u (C (-1 : ℝ)) = 0 := by
    apply rootMultiplicity_eq_zero
    simp [IsRoot]
  rw [hC0, zero_add]
  rcases hu with rfl | rfl
  · have h1 : rootMultiplicity (1 : ℝ) (X - C 1) = 1 := by
      simpa using rootMultiplicity_X_sub_C_self (x := (1 : ℝ))
    have h2 : rootMultiplicity (1 : ℝ) (X - C (-1)) = 0 := by
      apply rootMultiplicity_eq_zero
      intro hr
      simp [IsRoot] at hr
    omega
  · have h1 : rootMultiplicity (-1 : ℝ) (X - C 1) = 0 := by
      apply rootMultiplicity_eq_zero
      intro hr
      simp [IsRoot] at hr
      norm_num at hr
    have h2 : rootMultiplicity (-1 : ℝ) (X - C (-1)) = 1 := by
      simpa using rootMultiplicity_X_sub_C_self (x := (-1 : ℝ))
    omega

theorem solution : type_of% @OMA.S_mo_335769.main := by
  intro n m A D B hid u hu
  have hrm := congrArg (rootMultiplicity u) hid
  have hL : (1 - (X : ℝ[X]) ^ 2) ^ n * full B ≠ 0 :=
    mul_ne_zero (pow_ne_zero n one_sub_X_sq_ne_zero) (full_ne_zero B)
  have hR : (1 - (X : ℝ[X]) ^ 2) ^ m * reduced A D ≠ 0 :=
    mul_ne_zero (pow_ne_zero m one_sub_X_sq_ne_zero) (reduced_ne_zero A D)
  rw [rootMultiplicity_mul hL, rootMultiplicity_mul hR,
      rootMult_pow one_sub_X_sq_ne_zero u n, rootMult_pow one_sub_X_sq_ne_zero u m,
      rootMult_one_sub_X_sq hu] at hrm
  simpa using hrm

end OMA.P_mo_335769

theorem OMA.solution : type_of% @OMA.S_mo_335769.main :=
  OMA.P_mo_335769.solution
