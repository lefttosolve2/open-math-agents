import OMAReductions.R_FortuneConjecture_fortune_conjecture_R1_H2_R1
import Mathlib.Tactic
-- Step FortuneConjecture.fortune_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction FortuneConjecture.fortune_conjecture.R1.H2.R1
-- Credit: @ehsanmok
-- fortunateNumber n is the least m > 1 with P + m prime (P the primorial), so any such m bounds it (Nat.find_min').
-- For n >= 4 the hypothesis gives a prime q in (P + 2, P + p_(n+1)^2), and m = q - P works. For n <= 3 explicit
-- primes 2 + 3, 6 + 5, 30 + 7, 210 + 13 give bounds below 9, 25, 49, 121.

open FortuneConjecture

theorem OMA.solution : OMA.R_FortuneConjecture_fortune_conjecture_R1_H2_R1.H1 := by
  intro h n
  have key : ∀ m, 1 < m → (primorial (Nat.nth Nat.Prime n) + m).Prime → fortunateNumber n ≤ m :=
    fun m hm hp => Nat.find_min' _ ⟨hm, hp⟩
  by_cases hn : 4 ≤ n
  · obtain ⟨q, hq, h1, h2⟩ := h n hn
    have hle := key (q - primorial (Nat.nth Nat.Prime n)) (by omega)
      (by rw [show primorial (Nat.nth Nat.Prime n) + (q - primorial (Nat.nth Nat.Prime n)) = q by omega]
          exact hq)
    omega
  · interval_cases n
    · have := key 3 (by norm_num) (by rw [Nat.nth_prime_zero_eq_two, show primorial 2 = 2 by decide]; norm_num)
      rw [Nat.nth_prime_one_eq_three]; omega
    · have := key 5 (by norm_num) (by rw [Nat.nth_prime_one_eq_three, show primorial 3 = 6 by decide]; norm_num)
      rw [Nat.nth_prime_two_eq_five]; omega
    · have := key 7 (by norm_num) (by rw [Nat.nth_prime_two_eq_five, show primorial 5 = 30 by decide]; norm_num)
      rw [Nat.nth_prime_three_eq_seven]; omega
    · have := key 13 (by norm_num) (by rw [Nat.nth_prime_three_eq_seven, show primorial 7 = 210 by decide]; norm_num)
      rw [Nat.nth_prime_four_eq_eleven]; omega
