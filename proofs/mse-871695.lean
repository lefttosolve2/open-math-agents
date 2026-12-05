import OMAStatements.S_mse_871695
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_871695.main := by
  intro n hn d h1 h2
  have h3 : (d : ℤ) ∣ 2 := by
    have h := dvd_sub h2 h1
    rwa [add_sub_cancel_left] at h
  have h4 : d ∣ 2 := by exact_mod_cast h3
  have h5 : d ≤ 2 := Nat.le_of_dvd (by norm_num) h4
  obtain ⟨k, hk⟩ := hn
  interval_cases d
  · rw [Nat.cast_zero, zero_dvd_iff] at h1
    omega
  · rfl
  · push_cast at h1
    omega
