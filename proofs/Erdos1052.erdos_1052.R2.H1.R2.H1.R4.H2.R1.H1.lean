import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H2.R1
-- Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H2.R1. Credit: @palvimaki.
-- H1 := ∀ (S : Finset ℕ) (f : ℕ → ℕ) (t q e : ℕ), t ∈ S → q.Prime →
--        q ^ e ∣ ∏ r ∈ S, f r → (∀ r ∈ S, r ≠ t → ¬ q ∣ f r) → q ^ e ∣ f t
--
-- Idea. The q-adic valuation is additive on a finite product.
-- 1. If f t = 0, then q ^ e divides f t.
-- 2. Else each factor f r with r ∈ S is not 0: for r ≠ t the prime q does not divide f r,
--    and q divides 0.
-- 3. Thus e is at most the q-adic valuation of the product. That valuation is the sum of the
--    valuations of the factors. Only the factor f t has a valuation that is not 0.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1.H1 := by
  intro S f t q e ht hq hdvd hothers
  by_cases h0 : f t = 0
  · simp [h0]
  have hne : ∀ r ∈ S, f r ≠ 0 := by
    intro r hr
    by_cases hrt : r = t
    · rw [hrt]; exact h0
    · intro hz
      exact hothers r hr hrt (by rw [hz]; exact dvd_zero q)
  have hsum : ∑ x ∈ S, (f x).factorization q = (f t).factorization q :=
    Finset.sum_eq_single_of_mem t ht fun r hr hrt =>
      (Nat.factorization_eq_zero_iff (f r) q).mpr (Or.inr (Or.inl (hothers r hr hrt)))
  refine (Nat.Prime.pow_dvd_iff_le_factorization hq h0).mpr ?_
  calc e ≤ (∏ x ∈ S, f x).factorization q :=
        (Nat.Prime.pow_dvd_iff_le_factorization hq (Finset.prod_ne_zero_iff.mpr hne)).mp hdvd
    _ = ∑ x ∈ S, (f x).factorization q := Nat.factorization_prod_apply hne
    _ = (f t).factorization q := hsum
