import OMAStatements.S_mse_2087379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2087379.main := by
  intro n p hp h
  have key : ∀ i, ((p i : ℕ) : ZMod 6) ^ 2 = 1 := by
    intro i
    obtain ⟨hpr, h5⟩ := hp i
    have h2 : ¬ 2 ∣ p i := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h
      omega
    have h3 : ¬ 3 ∣ p i := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp h
      omega
    have hr : p i % 6 = 1 ∨ p i % 6 = 5 := by omega
    rw [← ZMod.natCast_mod (p i) 6]
    rcases hr with hr | hr <;> rw [hr] <;> decide
  have hc := (ZMod.natCast_eq_zero_iff _ 6).mpr h
  push_cast at hc
  simp only [key, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hc
  exact (ZMod.natCast_eq_zero_iff n 6).mp hc
