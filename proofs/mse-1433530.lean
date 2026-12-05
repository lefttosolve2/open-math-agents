import OMAStatements.S_mse_1433530
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1433530.main := by
  intro k
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0
        simp at hr
      · exact ⟨r - 1, by omega⟩
    have e : 2 ^ k = s * (s + 2) := by
      have e0 : (s + 1) * (s + 1) = s * (s + 2) + 1 := by ring
      omega
    obtain ⟨i, -, hsi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ e.symm)
    obtain ⟨j, -, hsj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left _ e.symm)
    rcases i with _ | _ | i
    · norm_num at hsi
      subst hsi
      rcases j with _ | j
      · norm_num at hsj
      · rw [pow_succ] at hsj
        omega
    · norm_num at hsi
      subst hsi
      have h8 : (2 : ℕ) ^ k = 2 ^ 3 := e.trans (by norm_num)
      exact Nat.pow_right_injective (le_refl 2) h8
    · rw [hsi] at hsj
      have a4 : 2 ^ (i + 1 + 1) = 4 * 2 ^ i := by ring
      have a0 := Nat.two_pow_pos i
      rcases j with _ | _ | j
      · norm_num at hsj <;> omega
      · norm_num at hsj <;> omega
      · have b4 : 2 ^ (j + 1 + 1) = 4 * 2 ^ j := by ring
        omega
  · rintro rfl
    exact ⟨3, by norm_num⟩
