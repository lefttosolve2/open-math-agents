import OMAStatements.S_mse_2266638
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2266638.main := by
  intro p q hp hq hpq
  have hns : ¬ IsSquare (p * q) := by
    rintro ⟨m, hm⟩
    have h1 : p ∣ m * m := hm ▸ dvd_mul_right p q
    have h2 : p ∣ m := (Nat.Prime.dvd_mul hp).mp h1 |>.elim id id
    obtain ⟨t, rfl⟩ := h2
    have hq' : q = p * (t * t) := by
      have h3 : p * q = p * (p * (t * t)) := by rw [hm]; ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos h3
    have h4 : p ∣ q := ⟨t * t, hq'⟩
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h4)
  have e : ((p : ℝ) * q) = ((p * q : ℕ) : ℝ) := by push_cast; ring
  rw [e]
  exact irrational_sqrt_natCast_iff.mpr hns
