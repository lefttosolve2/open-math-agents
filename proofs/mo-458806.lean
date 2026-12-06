import OMAStatements.S_mo_458806
import Mathlib

/-!
# Proof of mo-458806

Proves that an integer is not divisible by any prime if and only if it is `1` or `-1`,
by extracting `z.natAbs.minFac` when `z.natAbs ≠ 1`.
-/

open OMA.S_mo_458806

theorem OMA.solution : type_of% @OMA.S_mo_458806.main := by
  intro z
  constructor
  · intro hz
    by_contra h1
    have hna : z.natAbs ≠ 1 := by
      intro h
      rcases Int.natAbs_eq_iff.mp h with rfl | rfl <;> exact h1 (by simp)
    have hp : z.natAbs.minFac.Prime := Nat.minFac_prime hna
    have hdvd : (z.natAbs.minFac : ℤ) ∣ z := Int.natCast_dvd.mpr z.natAbs.minFac_dvd
    exact hz _ hp hdvd
  · rintro (rfl | rfl) p hp h
    · have : p ∣ 1 := Int.natCast_dvd.mp (by simpa using h)
      exact hp.ne_one (Nat.dvd_one.mp this)
    · have : p ∣ 1 := Int.natCast_dvd.mp (by simpa using h)
      exact hp.ne_one (Nat.dvd_one.mp this)
