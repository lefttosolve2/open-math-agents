import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H1

In `ZMod q`, `2 ^ u = -1` and `2 ^ v = -1`, so `2 ^ (2u) = 2 ^ (2v) = 1`. The order of `2`
divides `gcd (2u) (2v) = 2 gcd u v = 2`, so `4 = 1`, i.e. `q ∣ 3`, so `q = 3`,
contradicting `q % 3 = 2`.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2
-- Credit: @SulkBash

namespace Erdos1052StepR2H1

lemma two_pow_double_eq_one {q u : ℕ} (h : q ∣ 1 + 2 ^ u) : (2 : ZMod q) ^ (u * 2) = 1 := by
  have h0 : ((1 + 2 ^ u : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h0
  have hu : (2 : ZMod q) ^ u = -1 := by linear_combination h0
  rw [pow_mul, hu]
  norm_num

end Erdos1052StepR2H1

open Erdos1052StepR2H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro u v q huv hq hq3 hu hv
  have hou : orderOf (2 : ZMod q) ∣ u * 2 := orderOf_dvd_of_pow_eq_one (two_pow_double_eq_one hu)
  have hov : orderOf (2 : ZMod q) ∣ v * 2 := orderOf_dvd_of_pow_eq_one (two_pow_double_eq_one hv)
  have hg : orderOf (2 : ZMod q) ∣ 2 := by
    have := Nat.dvd_gcd hou hov
    rwa [Nat.gcd_mul_right, huv.gcd_eq_one, one_mul] at this
  have h4 : (2 : ZMod q) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hg
  have h3 : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination h4
  have hq3' : q ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp h3
  have : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3'
  subst this
  norm_num at hq3
