import OMAReductions.R_oeis_a072217_R1
import Mathlib

/-!
# Proof of `oeis-a072217.R1.H3`
-/

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : OMA.R_oeis_a072217_R1.H3 := by
  try unfold OMA.R_oeis_a072217_R1.H3 OMA.S_oeis_a072217.step OMA.S_oeis_a072217.IsPal OMA.S_oeis_a072217.TakesSteps OMA.S_oeis_a072217.a
  try simp only [OMA.R_oeis_a072217_R1.H3, OMA.S_oeis_a072217.step, OMA.S_oeis_a072217.IsPal, OMA.S_oeis_a072217.TakesSteps, OMA.S_oeis_a072217.a] at *
  try simp only [Nat.count_eq_card_filter_range, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]
  first | decide +kernel | norm_num | (refine ⟨by decide, ?_⟩; norm_num; decide +kernel) | (refine ⟨by decide, by decide, ?_⟩; norm_num; decide +kernel)
