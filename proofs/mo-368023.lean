import OMAStatements.S_mo_368023
import Mathlib

/-- The sign cocycle with values in the units of `ℤ`. -/
def OMA.d368023 (a b c : ZMod 2) : ℤˣ := if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1

theorem OMA.c1368023 : ∀ a b c x : ZMod 2,
    OMA.d368023 b c x * (OMA.d368023 (a + b) c x)⁻¹ * OMA.d368023 a (b + c) x
      * (OMA.d368023 a b (c + x))⁻¹ * OMA.d368023 a b c = 1 := by decide

theorem OMA.c2368023 : ∀ a b c : ZMod 2,
    OMA.d368023 a b c * (OMA.d368023 a c b)⁻¹ * OMA.d368023 b c a * (OMA.d368023 b a c)⁻¹
      * OMA.d368023 c a b * (OMA.d368023 c b a)⁻¹ = 1 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_368023.main := by
  refine ⟨fun a b c => Units.map (Int.castRingHom ℂ : ℤ →* ℂ) (OMA.d368023 a b c), ?_, ?_, ?_⟩
  · intro a b c x
    have h := congrArg (Units.map (Int.castRingHom ℂ : ℤ →* ℂ)) (OMA.c1368023 a b c x)
    simpa only [map_mul, map_inv, map_one] using h
  · intro a b c
    have h := congrArg (Units.map (Int.castRingHom ℂ : ℤ →* ℂ)) (OMA.c2368023 a b c)
    simpa only [map_mul, map_inv, map_one] using h
  · rintro ⟨e, he⟩
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    have h111 := he 1 1 1
    have h011 := he 0 1 1
    have h110 := he 1 1 0
    beta_reduce at h111 h011 h110
    have v111 : OMA.d368023 1 1 1 = -1 := by decide
    have v011 : OMA.d368023 0 1 1 = 1 := by decide
    have v110 : OMA.d368023 1 1 0 = 1 := by decide
    rw [v111, h2] at h111
    rw [v011, h2, zero_add, map_one, mul_inv_cancel, one_mul] at h011
    rw [v110, h2, add_zero, map_one, mul_assoc (e 1 0 * (e 0 0)⁻¹), mul_inv_cancel, mul_one] at h110
    have e01 : e 0 1 = e 0 0 := (mul_inv_eq_one.1 h011.symm).symm
    have e10 : e 1 0 = e 0 0 := mul_inv_eq_one.1 h110.symm
    rw [e01, e10, inv_mul_cancel_right, mul_inv_cancel] at h111
    have h3 := congrArg (fun u : ℂˣ => (u : ℂ)) h111
    simp at h3
    norm_num at h3
