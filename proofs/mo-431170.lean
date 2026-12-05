import OMAStatements.S_mo_431170
import Mathlib

/-!
# Proof for MO 431170 (Bézout criterion for linear Diophantine equations)

We prove `OMA.S_mo_431170.main`: `(∃ x y : ℤ, a * x + b * y = c) ↔ Nat.gcd a b ∣ c`,
using divisibility of linear combinations in the forward direction and `Nat.gcd_eq_gcd_ab`
scaled by the quotient `c / gcd a b` in the backward direction.
-/

/-- Proof of `OMA.S_mo_431170.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_431170.main := by
  intro a b c
  constructor
  · rintro ⟨x, y, hxy⟩
    have ha : (Nat.gcd a b : ℤ) ∣ (a : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)
    have hb : (Nat.gcd a b : ℤ) ∣ (b : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)
    have hc : (Nat.gcd a b : ℤ) ∣ (c : ℤ) := by
      rw [← hxy]
      exact dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y)
    exact Int.natCast_dvd_natCast.mp hc
  · rintro ⟨k, hk⟩
    refine ⟨Nat.gcdA a b * k, Nat.gcdB a b * k, ?_⟩
    have hbez : (Nat.gcd a b : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b :=
      Nat.gcd_eq_gcd_ab a b
    calc
      (a : ℤ) * (Nat.gcdA a b * k) + (b : ℤ) * (Nat.gcdB a b * k)
          = ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) * k := by ring
      _ = (Nat.gcd a b : ℤ) * k := by rw [← hbez]
      _ = (c : ℤ) := by exact_mod_cast hk.symm
