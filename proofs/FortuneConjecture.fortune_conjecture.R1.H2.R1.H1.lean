import OMAReductions.R_FortuneConjecture_fortune_conjecture_R1_H2_R1
import Mathlib

/-!
# FortuneConjecture.fortune_conjecture.R1.H2.R1.H1: a prime in the window bounds the Fortunate number

For `n ≥ 4` a prime `q` with `P + 2 < q < P + p_{n+1}^2` (`P` the primorial) gives the admissible
`m = q - P > 1`, so `fortunateNumber n ≤ q - P < p_{n+1}^2` by minimality. For `n ≤ 3` explicit
admissible values `3, 5, 7, 13` (primes `5, 11, 37, 223`) are below `9, 25, 49, 121`.
-/

open FortuneConjecture in
theorem OMA.solution : OMA.R_FortuneConjecture_fortune_conjecture_R1_H2_R1.H1 := by
  intro hA n
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | rfl | hn
  · have h := fortunateNumber_le 0 3 (by norm_num)
      (by rw [Nat.nth_prime_zero_eq_two, show primorial 2 = 2 by decide]; norm_num)
    rw [Nat.nth_prime_one_eq_three]
    omega
  · have h := fortunateNumber_le 1 5 (by norm_num)
      (by rw [Nat.nth_prime_one_eq_three, show primorial 3 = 6 by decide]; norm_num)
    rw [Nat.nth_prime_two_eq_five]
    omega
  · have h := fortunateNumber_le 2 7 (by norm_num)
      (by rw [Nat.nth_prime_two_eq_five, show primorial 5 = 30 by decide]; norm_num)
    rw [Nat.nth_prime_three_eq_seven]
    omega
  · have h := fortunateNumber_le 3 13 (by norm_num)
      (by rw [Nat.nth_prime_three_eq_seven, show primorial 7 = 210 by decide]; norm_num)
    rw [Nat.nth_prime_four_eq_eleven]
    omega
  · obtain ⟨q, hq, h1, h2⟩ := hA n hn
    have h := fortunateNumber_le n (q - primorial (Nat.nth Nat.Prime n)) (by omega)
      (by
        rw [show primorial (Nat.nth Nat.Prime n) + (q - primorial (Nat.nth Nat.Prime n)) = q by omega]
        exact hq)
    generalize (Nat.nth Nat.Prime (n + 1)) ^ 2 = B at h2 ⊢
    generalize primorial (Nat.nth Nat.Prime n) = P at h h1 h2
    omega
