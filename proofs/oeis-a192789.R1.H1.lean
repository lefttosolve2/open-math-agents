import OMAReductions.R_oeis_a192789_R1
import Mathlib

-- A prime p that is not 1 modulo 12 has p % 4 = 3 or p % 3 = 2 (this covers p = 2 and p = 3).
-- p + 1 = 4m gives 4/p = 1/m + 1/(2pm) + 1/(2pm); p + 1 = 3m gives 4/p = 1/m + 1/p + 1/(pm).

theorem OMA.solution : OMA.R_oeis_a192789_R1.H1 := by
  intro n _ h12
  have hp : (OMA.S_oeis_a192789.pr n).Prime := Nat.prime_nth_prime _
  generalize OMA.S_oeis_a192789.pr n = p at hp h12 ⊢
  have h2 := hp.two_le
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcases : p % 4 = 3 ∨ p % 3 = 2 := by
    by_cases h2d : 2 ∣ p
    · right
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2d
      omega
    · by_cases h3d : 3 ∣ p
      · left
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3d
        omega
      · omega
  rcases hcases with h | h
  · obtain ⟨m, hm⟩ : ∃ m, p + 1 = 4 * m := ⟨(p + 1) / 4, by omega⟩
    have hq : (p : ℚ) = 4 * m - 1 := by
      have : ((p + 1 : ℕ) : ℚ) = ((4 * m : ℕ) : ℚ) := by rw [hm]
      push_cast at this; linarith
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hd : (4 * (m : ℚ) - 1) ≠ 0 := hq ▸ hp0
    refine ⟨m, 2 * p * m, 2 * p * m, by omega, ?_, le_refl _, ?_⟩
    · nlinarith
    · push_cast
      rw [hq]
      field_simp
      ring
  · obtain ⟨m, hm⟩ : ∃ m, p + 1 = 3 * m := ⟨(p + 1) / 3, by omega⟩
    have hq : (p : ℚ) = 3 * m - 1 := by
      have : ((p + 1 : ℕ) : ℚ) = ((3 * m : ℕ) : ℚ) := by rw [hm]
      push_cast at this; linarith
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hd : (3 * (m : ℚ) - 1) ≠ 0 := hq ▸ hp0
    refine ⟨m, p, p * m, by omega, by omega, ?_, ?_⟩
    · nlinarith
    · push_cast
      rw [hq]
      field_simp
      ring
