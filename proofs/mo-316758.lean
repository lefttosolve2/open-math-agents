import OMAStatements.S_mo_316758
import Mathlib

/-!
# Proof of MO 316758: Support of the product of nonnegative polynomials

Writing `(A * B).coeff i = ∑ p ∈ Finset.antidiagonal i, A.coeff p.1 * B.coeff p.2`:
* Nonnegativity of `A.coeff` and `B.coeff` gives `(A * B).coeff i ≥ 0`.
* `(A * B).coeff i > 0` iff at least one term `A.coeff j * B.coeff k` with `j + k = i` is positive.
-/

theorem OMA.solution : type_of% @OMA.S_mo_316758.main := by
  intro n A B _ _ hA hB i
  constructor
  · rw [Polynomial.coeff_mul]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hA p.1) (hB p.2)
  · constructor
    · intro hpos
      by_contra hnone
      push Not at hnone
      have hzero : (A * B).coeff i = 0 := by
        rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp_sum : p.1 + p.2 = i := by simpa using hp
        have hA0 := hA p.1
        have hB0 := hB p.2
        rcases eq_or_lt_of_le hA0 with ha | ha
        · simp [← ha]
        · have hb : B.coeff p.2 = 0 := le_antisymm (hnone p.1 p.2 hp_sum ha) hB0
          simp [hb]
      linarith
    · rintro ⟨j, k, hjk, hj, hk⟩
      rw [Polynomial.coeff_mul]
      have hmem : (j, k) ∈ Finset.HasAntidiagonal.antidiagonal i := by simpa using hjk
      have hterm : 0 < A.coeff j * B.coeff k := mul_pos hj hk
      have hle : A.coeff j * B.coeff k ≤
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, A.coeff p.1 * B.coeff p.2 :=
        Finset.single_le_sum (fun (p : ℕ × ℕ) _ => mul_nonneg (hA p.1) (hB p.2)) hmem
      linarith
