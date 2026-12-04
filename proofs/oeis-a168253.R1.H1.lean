import OMAReductions.R_oeis_a168253_R1
import Mathlib

/-!
# Step `oeis-a168253.R1.H1`: Prime Gap Ratio Base Witness `good 1 5`
-/

theorem OMA.solution : OMA.R_oeis_a168253_R1.H1 := by
  unfold OMA.R_oeis_a168253_R1.H1 OMA.S_oeis_a168253.good
  have hc5 : Nat.count Nat.Prime 5 = 2 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  refine ⟨by decide, by decide, ?_⟩
  rw [hc5, Nat.nth_prime_one_eq_three, Nat.nth_prime_three_eq_seven]
  norm_num
