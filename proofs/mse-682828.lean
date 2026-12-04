import OMAStatements.S_mse_682828
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_682828.main := by
  have key : ∀ m : ℕ, m % 6 = 5 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 6 = 5 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      have hm1 : m ≠ 1 := by omega
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      obtain ⟨q, rfl⟩ := hpm
      have h2 := hp.two_le
      have hmod : (p % 6) * (q % 6) % 6 = 5 := by rw [← Nat.mul_mod]; exact hm
      have hp6 : p % 6 < 6 := Nat.mod_lt _ (by norm_num)
      have hq6 : q % 6 < 6 := Nat.mod_lt _ (by norm_num)
      by_cases h5 : p % 6 = 5
      · exact ⟨p, hp, dvd_mul_right p q, h5⟩
      · have hq5 : q % 6 = 5 := by
          have hmod' := hmod
          generalize p % 6 = a at hmod' hp6 h5
          generalize q % 6 = b at hmod' hq6 ⊢
          interval_cases a <;> interval_cases b <;> omega
        have hq0 : 0 < q := by omega
        have hqlt : q < p * q := by nlinarith
        obtain ⟨r, hr, hrq, hr5⟩ := ih q hqlt hq5
        exact ⟨r, hr, dvd_mul_of_dvd_right hrq p, hr5⟩
  intro k
  exact key (6 * k + 5) (by omega)
