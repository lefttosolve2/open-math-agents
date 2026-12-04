import OMAReductions.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1_H2_R1
import Mathlib

/-!
# MinimalPrime.base_seventeen_f19_family_minimal_prime_question.R1.H2.R1.H1: closed form

With `16 * ∑_{i<N} 17^i + 1 = 17^N` one has
`(4105 * 17^N - 9) / 16 = 256 * 17^N + 9 * ∑_{i<N} 17^i`, so the two prime conditions coincide.
-/

namespace OMA.MinPrimeH1

lemma geo (N : ℕ) : 16 * ∑ i ∈ Finset.range N, 17 ^ i + 1 = 17 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

lemma key (N : ℕ) : (4105 * 17 ^ N - 9) / 16 = 256 * 17 ^ N + 9 * ∑ i ∈ Finset.range N, 17 ^ i := by
  have h := geo N
  generalize 17 ^ N = X at h ⊢
  generalize ∑ i ∈ Finset.range N, 17 ^ i = S at h ⊢
  rw [show 4105 * X - 9 = 16 * (256 * X + 9 * S) by omega]
  omega

end OMA.MinPrimeH1

open OMA.MinPrimeH1 in
theorem OMA.solution :
    OMA.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1_H2_R1.H1 := by
  rintro ⟨t, ht⟩
  exact ⟨t, by rw [key]; exact ht⟩
