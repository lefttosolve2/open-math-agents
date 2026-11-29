import OMAStatements.S_arxiv_2611_01243
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_01243.main := by
  intro n k p q hn hk hp hrec hsum
  have htel : ∀ j ≤ k, p 0 - p j =
      (∑ i ∈ Finset.range j, (p (i+1) + q i - 1)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [Finset.sum_range_succ]
      have hi := ih (by omega)
      have hr := (hrec j (by omega)).2.2.2
      omega
  have hbin : ∀ j ≤ k, p 0 - 1 =
      (p j - 1) * (2 : ℤ)^j + ∑ i ∈ Finset.range j, q i * 2^i := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [Finset.sum_range_succ, pow_succ]
      have hi := ih (by omega)
      have hr := (hrec j (by omega)).2.2.2
      linear_combination hi + (2 : ℤ)^j * hr
  constructor
  · have ht := htel k (le_refl k)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at ht
    simp only [Finset.sum_const_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ht
    rw [hp] at ht
    omega
  · simpa [hp] using hbin k (le_refl k)