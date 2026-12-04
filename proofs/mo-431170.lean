import OMAStatements.S_mo_431170
import Mathlib

-- Problem: mo-431170, a x + b y = c is solvable in integers iff gcd a b divides c
-- Upstream: formal-conjectures statements/mo-431170.lean:0 (declaration OMA.S_mo_431170.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_431170.main := by
  intro a b c
  constructor
  · rintro ⟨x, y, h⟩
    have h1 : ((Nat.gcd a b : ℕ) : ℤ) ∣ (a : ℤ) * x + (b : ℤ) * y :=
      dvd_add
        (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)) x)
        (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)) y)
    rw [h] at h1
    exact Int.natCast_dvd_natCast.mp h1
  · rintro ⟨k, hk⟩
    refine ⟨Nat.gcdA a b * k, Nat.gcdB a b * k, ?_⟩
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hk]
    push_cast
    rw [h]
    ring
