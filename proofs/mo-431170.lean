import OMAStatements.S_mo_431170

namespace OMA.P_mo_431170
open OMA.S_mo_431170

theorem solution : ∀ a b c : ℕ,
    (∃ x y : ℤ, (a : ℤ)*x + (b : ℤ)*y = c) ↔ Nat.gcd a b ∣ c := by
  intro a b c
  constructor
  · rintro ⟨x, y, hxy⟩
    have ha : (Nat.gcd a b : ℤ) ∣ (a : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left a b)
    have hb : (Nat.gcd a b : ℤ) ∣ (b : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right a b)
    have hc : (Nat.gcd a b : ℤ) ∣ (c : ℤ) := by
      rw [← hxy]
      exact dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y)
    exact Int.ofNat_dvd.mp hc
  · rintro ⟨k, hk⟩
    refine ⟨(Nat.gcdA a b) * (k : ℤ), (Nat.gcdB a b) * (k : ℤ), ?_⟩
    have hbez : (Nat.gcd a b : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b :=
      Nat.gcd_eq_gcd_ab a b
    have hck : (c : ℤ) = (Nat.gcd a b : ℤ) * (k : ℤ) := by exact_mod_cast hk
    linear_combination -(k : ℤ) * hbez - hck

end OMA.P_mo_431170

theorem OMA.solution : type_of% @OMA.S_mo_431170.main := OMA.P_mo_431170.solution
