import OMAReductions.R_OeisA130911_conjecture_R1_H2_R1

-- Step OeisA130911.conjecture.R1.H2.R1.H1: hypothesis H1 of reduction OeisA130911.conjecture.R1.H2.R1
-- Credit: @eraZnus
-- H1 := (∀ n : ℕ, 1000000 < n →     n ≤ 2 * ((Finset.Ico 4 n).filter       (fun i => (Nat.digits 2 (Nat.nth Nat.Prime i)).sum % 2 = 1)).card + 4) →   (∀ n : ℕ, 1000000 < n → OeisA130911.a n ≥ 0)

/-! `a n` sums `±1` over the first `n` primes, so it equals twice the number of odious primes
minus the number of primes counted. The first four primes `2, 3, 5, 7` contribute `1 - 1 - 1 + 1 = 0`,
so for `n > 10^6` the hypothesis `n ≤ 2 * #odious(4 ≤ i < n) + 4` is exactly `a n ≥ 0`. -/

namespace OMA.A130911H1

/-- A sum of signs is twice the number of `+1` terms minus the number of terms. -/
lemma sum_sign (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ∑ i ∈ s, (if p i then (1 : ℤ) else -1) = 2 * ((s.filter p).card : ℤ) - (s.card : ℤ) := by
  have hc : ((s.filter p).card : ℤ) + ((s.filter (fun a => ¬ p a)).card : ℤ) = (s.card : ℤ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := s) p
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  simp only [nsmul_eq_mul, mul_one, mul_neg]
  linarith

end OMA.A130911H1

open OMA.A130911H1 in
theorem OMA.solution : OMA.R_OeisA130911_conjecture_R1_H2_R1.H1 := by
  intro h n hn
  have h4 : 4 ≤ n := by omega
  have hfirst : ∑ i ∈ Finset.range 4, OeisA130911.signWeight (Nat.nth Nat.Prime i) = 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
    norm_num [OeisA130911.signWeight, Nat.digits_def']
  have hIco : ∑ i ∈ Finset.Ico 4 n, OeisA130911.signWeight (Nat.nth Nat.Prime i) =
      2 * (((Finset.Ico 4 n).filter
        (fun i => (Nat.digits 2 (Nat.nth Nat.Prime i)).sum % 2 = 1)).card : ℤ) -
        ((Finset.Ico 4 n).card : ℤ) := by
    simp only [OeisA130911.signWeight]
    exact sum_sign _ _
  have hb := h n hn
  unfold OeisA130911.a
  rw [← Finset.sum_range_add_sum_Ico _ h4, hfirst, hIco, Nat.card_Ico]
  omega
