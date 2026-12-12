import OMAStatements.S_mse_2464649
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2464649.main := by
  intro p hp
  have hp2 := hp.two_le
  constructor
  · rintro ⟨m, hm⟩
    have hm2 : 2 ≤ m := by
      by_contra h
      push_neg at h
      interval_cases m <;> omega
    have hfac : p = (m - 1) * (m + 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have e : (k + 1) * (k + 1) = k * (k + 1 + 1) + 1 := by ring
      omega
    have hd : m - 1 ∣ p := by
      rw [hfac]
      exact dvd_mul_right _ _
    rcases hp.eq_one_or_self_of_dvd (m - 1) hd with h | h
    · have e2 : m = 2 := by omega
      subst e2
      omega
    · exfalso
      have h3 : p * 3 ≤ p * (m + 1) := Nat.mul_le_mul_left p (by omega)
      rw [h] at hfac
      omega
  · rintro rfl
    exact ⟨2, by norm_num⟩
