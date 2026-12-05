import OMAStatements.S_mse_987620
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_987620.main := by
  intro p q hp hq hpq
  rw [show ((p : ℝ) * q) = ((p * q : ℕ) : ℝ) by push_cast; ring, irrational_sqrt_natCast_iff]
  rintro ⟨r, hr⟩
  have h1 : p ∣ r * r := ⟨q, hr.symm⟩
  have h2 : p ∣ r := ((Nat.Prime.dvd_mul hp).mp h1).elim id id
  obtain ⟨s, rfl⟩ := h2
  have h3 : q = s * (p * s) := by
    have : p * q = p * (s * (p * s)) := by rw [hr]; ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have h4 : p ∣ q := ⟨s * s, by rw [h3]; ring⟩
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h4)
