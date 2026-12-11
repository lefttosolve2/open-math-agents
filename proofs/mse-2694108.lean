import OMAStatements.S_mse_2694108
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2694108.main := by
  rintro a b hg p q hp hq ⟨n, hn⟩ ⟨m, hm⟩
  have ha : ((Int.gcd a b : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left a b
  have hb : ((Int.gcd a b : ℕ) : ℤ) ∣ b := Int.gcd_dvd_right a b
  have h1 : ((Int.gcd a b : ℕ) : ℤ) ∣ (p : ℤ) := hn ▸ dvd_add (dvd_mul_of_dvd_left ha n) hb
  have h2 : ((Int.gcd a b : ℕ) : ℤ) ∣ (q : ℤ) := hm ▸ dvd_add (dvd_mul_of_dvd_left ha m) hb
  rw [Int.natCast_dvd_natCast] at h1 h2
  have e1 := (Nat.Prime.eq_one_or_self_of_dvd hp _ h1).resolve_left (by omega)
  have e2 := (Nat.Prime.eq_one_or_self_of_dvd hq _ h2).resolve_left (by omega)
  omega
