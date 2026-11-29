import OMAStatements.S_mo_405409
import Mathlib

-- Problem: tests for a zero permanent of a (1,-1,0)-matrix (MathOverflow 405409)
-- Credit: @yhay81
-- perm A - det A = ∑ σ (1 - sign σ) ∏ A (σ i) i, and 1 - sign σ is 0 or 2, so perm ≡ det mod 2.
-- The permanent of |A| is ∑ σ |∏ A (σ i) i|, a sum of nonnegative terms; if it vanishes, every
-- product vanishes, so the permanent of A vanishes.

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_405409.main := by
  intro n A _
  refine ⟨?_, ?_⟩
  · intro hodd hzero
    have hdvd : (2 : ℤ) ∣ A.permanent - A.det := by
      rw [Matrix.permanent, Matrix.det_apply, ← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro σ _
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h, one_smul, sub_self]
        exact dvd_zero 2
      · rw [h, Units.neg_smul, one_smul, sub_neg_eq_add, ← two_mul]
        exact dvd_mul_right 2 _
    rw [hzero, zero_sub, dvd_neg] at hdvd
    exact (Int.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hdvd)
  · intro h
    rw [Matrix.permanent] at h ⊢
    have hterm : ∀ σ : Equiv.Perm (Fin n), ∏ i, (Matrix.of fun i j => |A i j|) (σ i) i
        = |∏ i, A (σ i) i| := by
      intro σ
      rw [Finset.abs_prod]
      rfl
    simp only [hterm] at h
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => abs_nonneg _)] at h
    exact Finset.sum_eq_zero fun σ hσ => abs_eq_zero.1 (h σ hσ)
