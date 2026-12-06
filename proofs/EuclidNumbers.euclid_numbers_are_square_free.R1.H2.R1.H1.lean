import OMAReductions.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1
import Mathlib

/-!
# EuclidNumbers.euclid_numbers_are_square_free.R1.H2.R1.H1: the residue test gives squarefreeness

For `n ≥ 6`: if `q^2 > E_n` it cannot divide `E_n > 0`; otherwise `q^2 ∣ E_n = 1 + ∏ p_i` means the
product is `-1` in `ZMod (q^2)`, which the hypothesis excludes. For `n ≤ 5` the Euclid numbers
`2, 3, 7, 31, 211, 2311` are prime, hence not divisible by the square of a prime.
-/

namespace OMA.EuclidH1

lemma notsq (E q : ℕ) (hE : E.Prime) (hq : q.Prime) : ¬ q ^ 2 ∣ E := by
  intro hdvd
  rcases Nat.Prime.eq_one_or_self_of_dvd hE (q ^ 2) hdvd with h | h
  · have := hq.two_le
    nlinarith
  · have hqd : q ∣ E := ⟨q, by rw [← h]; ring⟩
    rcases Nat.Prime.eq_one_or_self_of_dvd hE q hqd with h' | h'
    · exact hq.one_lt.ne' h'
    · rw [h'] at h
      have := hE.two_le
      nlinarith

end OMA.EuclidH1

open OMA.EuclidH1 in
theorem OMA.solution : OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1.H1 := by
  intro hA n q hq hle hdvd
  by_cases hn : 6 ≤ n
  · by_cases hsz : q ^ 2 ≤ 1 + ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i
    · apply hA n q hn hq hle hsz
      have h0 := (ZMod.natCast_eq_zero_iff (EuclidNumbers.Euclid n) (q ^ 2)).mpr hdvd
      unfold EuclidNumbers.Euclid at h0
      push_cast at h0
      linear_combination h0
    · have hpos : 0 < EuclidNumbers.Euclid n := by
        show 0 < 1 + ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i
        omega
      exact hsz (Nat.le_of_dvd hpos hdvd)
  · have e : ∀ k, EuclidNumbers.Euclid k = 1 + ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i :=
      fun k => rfl
    interval_cases n <;>
      simp only [e, Finset.prod_range_succ, Finset.prod_range_zero, Nat.nth_prime_zero_eq_two,
        Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
        Nat.nth_prime_four_eq_eleven] at hdvd <;>
      norm_num at hdvd <;>
      exact notsq _ q (by norm_num) hq hdvd
