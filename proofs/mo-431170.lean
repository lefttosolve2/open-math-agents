import OMAStatements.S_mo_431170
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431170.main := by
  intro a b c
  constructor
  · rintro ⟨x, y, h⟩
    have ha : ((Nat.gcd a b : ℕ) : ℤ) ∣ (a : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)
    have hb : ((Nat.gcd a b : ℕ) : ℤ) ∣ (b : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)
    have hc : ((Nat.gcd a b : ℕ) : ℤ) ∣ (c : ℤ) := by
      rw [← h]
      exact dvd_add (Dvd.dvd.mul_right ha x) (Dvd.dvd.mul_right hb y)
    exact Int.natCast_dvd_natCast.mp hc
  · rintro ⟨k, rfl⟩
    refine ⟨Nat.gcdA a b * k, Nat.gcdB a b * k, ?_⟩
    push_cast
    rw [Nat.gcd_eq_gcd_ab a b]
    ring
