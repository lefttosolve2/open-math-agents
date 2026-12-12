import OMAStatements.S_mse_2221109
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2221109.main := by
  intro p hp
  constructor
  · intro h
    by_contra h3
    by_cases h2 : p = 2
    · subst h2
      norm_num at h
    · have hodd : Odd p := hp.odd_of_ne_two h2
      have hp3 : ¬ 3 ∣ p := fun hd => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
      have ha : 3 ∣ 2 ^ p + 1 := by
        have := hodd.nat_add_dvd_pow_add_pow 2 1
        rwa [one_pow] at this
      have hb : 3 ∣ p ^ 2 + 2 := by
        rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with r | r
        · obtain ⟨q, hq⟩ : ∃ q, p = 3 * q + 1 := ⟨p / 3, by omega⟩
          rw [hq]
          exact ⟨3 * q ^ 2 + 2 * q + 1, by ring⟩
        · obtain ⟨q, hq⟩ : ∃ q, p = 3 * q + 2 := ⟨p / 3, by omega⟩
          rw [hq]
          exact ⟨3 * q ^ 2 + 4 * q + 2, by ring⟩
      have hd : 3 ∣ 2 ^ p + p ^ 2 := by omega
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp hd
      have hsq : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
      have hpos : 0 < 2 ^ p := by positivity
      linarith
  · rintro rfl
    norm_num
