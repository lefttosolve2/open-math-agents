import OMAStatements.S_mse_2125958
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2125958.main := by
  intro p hp hq h
  have h2 := hp.two_le
  by_cases h3 : p = 3
  · subst h3
    norm_num at h
  · have hp3 : ¬ 3 ∣ p := fun hd => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
    have hq3 : ¬ 3 ∣ 8 * p - 1 := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    have hr : 3 ∣ 8 * p + 1 := by
      rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h1 | h1
      · omega
      · exact absurd (by omega : 3 ∣ 8 * p - 1) hq3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp hr
    omega
