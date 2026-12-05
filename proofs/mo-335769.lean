import OMAStatements.S_mo_335769
open Matrix Polynomial
open OMA.S_mo_335769
namespace OMAAux_S_mo_335769

theorem main_aux : ∀ (n m : ℕ) (A D : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ),
    (1 - X ^ 2) ^ n * full B = (1 - X ^ 2) ^ m * reduced A D →
    ∀ u : ℝ, u = 1 ∨ u = -1 →
      n + rootMultiplicity u (full B) = m + rootMultiplicity u (reduced A D)  := by
  intro n m A D B h u hu
  have u2 : u * u = 1 := by
    rcases hu with rfl | rfl <;> norm_num
  have F0 : full B ≠ 0 := by
    intro e
    have h1 : (full B).eval 0 = 1 := by
      unfold full
      rw [← coe_evalRingHom, RingHom.map_det]
      have : (evalRingHom (0:ℝ)).mapMatrix
          ((1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ[X]) - (X : ℝ[X]) • B.map (C : ℝ →+* ℝ[X])) = 1 := by
        ext i j
        simp [Matrix.one_apply, apply_ite (eval (0:ℝ))]
      rw [this, det_one]
    rw [e, eval_zero] at h1
    exact zero_ne_one h1
  have fac : (1 - X ^ 2 : ℝ[X]) = (X - C u) * (-(X + C u)) := by
    have : (C u : ℝ[X]) * C u = 1 := by rw [← C_mul, u2, C_1]
    linear_combination (-1 : ℝ[X]) * this
  have q0 : (1 - X ^ 2 : ℝ[X]) ≠ 0 := by
    intro e
    have h1 := congrArg (eval 0) e
    simp at h1
  have rm1 : rootMultiplicity u (1 - X ^ 2 : ℝ[X]) = 1 := by
    have ne : (X - C u) * (-(X + C u)) ≠ (0 : ℝ[X]) := fac ▸ q0
    rw [fac, rootMultiplicity_mul ne, rootMultiplicity_X_sub_C_self]
    have : rootMultiplicity u (-(X + C u) : ℝ[X]) = 0 := by
      apply rootMultiplicity_eq_zero
      intro r
      simp only [IsRoot.def, eval_neg, eval_add, eval_X, eval_C, neg_eq_zero] at r
      have u0 : u = 0 := by linarith
      rw [u0, mul_zero] at u2
      exact zero_ne_one u2
    rw [this]
  have rmpow : ∀ k : ℕ, rootMultiplicity u ((1 - X ^ 2 : ℝ[X]) ^ k) = k := by
    intro k
    rw [← count_roots, roots_pow, Multiset.count_nsmul, count_roots, rm1, mul_one]
  have L0 : (1 - X ^ 2 : ℝ[X]) ^ n * full B ≠ 0 := mul_ne_zero (pow_ne_zero _ q0) F0
  have R0 : (1 - X ^ 2 : ℝ[X]) ^ m * reduced A D ≠ 0 := h ▸ L0
  have h2 := congrArg (rootMultiplicity u) h
  rwa [rootMultiplicity_mul L0, rootMultiplicity_mul R0, rmpow, rmpow] at h2
end OMAAux_S_mo_335769

theorem OMA.solution : type_of% @OMA.S_mo_335769.main := by exact @OMAAux_S_mo_335769.main_aux
