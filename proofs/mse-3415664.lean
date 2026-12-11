import OMAStatements.S_mse_3415664
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3415664.main := by
  ext g
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    have h1 := Nat.gcd_dvd_left (n ^ 2 + 2) (n ^ 4 + 4)
    have h2 := Nat.gcd_dvd_right (n ^ 2 + 2) (n ^ 4 + 4)
    generalize Nat.gcd (n ^ 2 + 2) (n ^ 4 + 4) = d at h1 h2 ⊢
    have h8 : d ∣ 8 := by
      have e : (n ^ 2 + 2) * (n ^ 2 + 2) = (n ^ 4 + 4) + 4 * n ^ 2 := by ring
      have h3 := dvd_mul_of_dvd_left h1 (n ^ 2 + 2)
      rw [e] at h3
      have h4 : d ∣ 4 * n ^ 2 := (Nat.dvd_add_right h2).mp h3
      have e2 : 4 * (n ^ 2 + 2) = 4 * n ^ 2 + 8 := by ring
      have h5 := dvd_mul_of_dvd_right h1 4
      rw [e2] at h5
      exact (Nat.dvd_add_right h4).mp h5
    have hle : d ≤ 8 := Nat.le_of_dvd (by norm_num) h8
    have hsq : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
      rw [Nat.pow_mod]
      have := Nat.mod_lt n (by norm_num : 4 > 0)
      interval_cases h : n % 4 <;> norm_num
    obtain ⟨t, ht⟩ := h1
    generalize n ^ 2 = N at hsq ht
    interval_cases d <;> omega
  · rintro (rfl | rfl)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
