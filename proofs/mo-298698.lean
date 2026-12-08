import OMAStatements.S_mo_298698
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Ring

open Polynomial OMA.S_mo_298698

theorem OMA.solution : type_of% @OMA.S_mo_298698.main := by
  intro bound depth
  refine ⟨⟨X + 1, by unfold sharedInput; ring⟩, ?_, ?_⟩
  · let c : ℚ := (Nat.factorial bound : ℚ) ^ depth
    have hc : c ≠ 0 := by
      dsimp [c]
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero bound))
    have hmap : (shiftedInput bound depth).map (Int.castRingHom ℚ) = X ^ 2 + X + C c := by
      simp [sharedInput, shiftedInput, c]
    rw [hmap]
    refine ⟨-C c⁻¹ * (X + 1), C c⁻¹, ?_⟩
    calc
      (-C c⁻¹ * (X + 1)) * X + C c⁻¹ * (X ^ 2 + X + C c) = C c⁻¹ * C c := by ring
      _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
  · intro p k hp hp_bound hk
    have hp_factorial : (p : ℤ) ∣ (Nat.factorial bound : ℤ) := by
      exact_mod_cast Nat.dvd_factorial hp.pos hp_bound
    have hdiv : (p : ℤ) ^ k ∣ (Nat.factorial bound : ℤ) ^ depth :=
      (pow_dvd_pow_of_dvd hp_factorial k).trans (pow_dvd_pow _ hk)
    have hcast : (((Nat.factorial bound : ℤ) ^ depth : ℤ) : ZMod (p ^ k)) = 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
      simpa only [Nat.cast_pow] using hdiv
    rw [shiftedInput, Polynomial.map_add, Polynomial.map_C]
    change sharedInput.map (Int.castRingHom (ZMod (p ^ k))) +
      C (((Nat.factorial bound : ℤ) ^ depth : ℤ) : ZMod (p ^ k)) = _
    rw [hcast, C_0, add_zero]
