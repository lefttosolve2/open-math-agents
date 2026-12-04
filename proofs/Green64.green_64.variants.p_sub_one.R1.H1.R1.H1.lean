import OMAReductions.R_Green64_green_64_variants_p_sub_one_R1_H1_R1
import Mathlib

/-!
# Green64.green_64.variants.p_sub_one.R1.H1.R1.H1: unbounded witnesses give an infinite set

A prime `q ≥ 3` (so `Ω q = 1`, `q` odd) or a product `q r` of two odd primes (`Ω = 2`) with
`2 m + 1` prime, beyond every bound, makes the set infinite.
-/

open ArithmeticFunction in
theorem OMA.solution : OMA.R_Green64_green_64_variants_p_sub_one_R1_H1_R1.H1 := by
  intro hA
  apply Set.infinite_of_forall_exists_gt
  intro a
  rcases hA (a + 1) with ⟨q, hq1, hq3, hqp, h2q⟩ | ⟨q, r, hqr, hq3, hqr', hqp, hrp, h2⟩
  · refine ⟨q, ⟨hqp.odd_of_ne_two (by omega), h2q, ?_⟩, by omega⟩
    rw [cardFactors_apply_prime hqp]
    norm_num
  · refine ⟨q * r, ⟨Odd.mul (hqp.odd_of_ne_two (by omega)) (hrp.odd_of_ne_two (by omega)), h2, ?_⟩,
      by omega⟩
    rw [cardFactors_mul hqp.ne_zero hrp.ne_zero, cardFactors_apply_prime hqp,
      cardFactors_apply_prime hrp]
