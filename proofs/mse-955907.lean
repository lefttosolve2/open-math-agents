import OMAStatements.S_mse_955907
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_955907.main := by
  intro n
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := by
      rcases m with _ | m
      · simp at hm
      · exact ⟨m, rfl⟩
    have hk : k * (k + 2) = 2 ^ n := by linarith
    obtain ⟨i, -, hki⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ hk)
    obtain ⟨j, -, hkj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left _ hk)
    rcases i with _ | _ | i
    · rw [hki] at hkj
      rcases j with _ | j
      · norm_num at hkj
      · rw [pow_succ] at hkj
        omega
    · rw [hki] at hk
      have e : (2 : ℕ) ^ n = 2 ^ 3 := by norm_num at hk ⊢; omega
      exact Nat.pow_right_injective le_rfl e
    · rw [hki] at hkj
      rcases j with _ | _ | j
      · omega
      · have : 0 < 2 ^ (i + 2) := by positivity
        first | omega | (norm_num at hkj; done) | (norm_num at hkj; omega)
      · rw [pow_succ, pow_succ] at hkj
        rw [pow_succ, pow_succ] at hkj
        omega
  · rintro rfl
    exact ⟨3, by norm_num⟩
