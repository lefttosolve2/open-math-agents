import OMAStatements.S_mse_785465
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_785465.main := by
  intro a b c _ _ hac hbc
  have h1 : lcm a b ∣ c := lcm_dvd hac hbc
  have h2 : a * b ∣ gcd a b * lcm a b := (GCDMonoid.gcd_mul_lcm a b).symm.dvd
  rw [Int.coe_gcd]
  exact h2.trans (by rw [mul_comm c]; exact mul_dvd_mul_left _ h1)
