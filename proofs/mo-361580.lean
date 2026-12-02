import OMAStatements.S_mo_361580
import Mathlib

open OMA.S_mo_361580 in
theorem OMA.solution : type_of% @OMA.S_mo_361580.main := by
  intro G X H _ _ _ φ
  have key : ∀ (g : G) (f : X → H) (y : X), (onFunctions G X H g) f y = f (g⁻¹ • y) := fun _ _ _ => rfl
  constructor
  · intro hc
    have h1 : ∀ x, φ 1 x = 1 := by
      intro x
      have := hc 1 1 x
      simp only [one_mul, one_smul] at this
      exact left_eq_mul.mp this
    refine ⟨{ toFun := fun g => ⟨fun y => φ g (g⁻¹ • y), g⟩, map_one' := ?_, map_mul' := ?_ }, ?_, ?_⟩
    · ext y
      · simp [h1]
      · rfl
    · intro g k
      ext y
      · simp only [SemidirectProduct.mul_left, Pi.mul_apply, key]
        rw [mul_inv_rev, mul_smul, hc g k, smul_inv_smul]
      · rfl
    · intro g; rfl
    · intro g x
      show φ g (g⁻¹ • g • x) = φ g x
      rw [inv_smul_smul]
  · rintro ⟨s, hr, hl⟩ g k x
    have := congrArg SemidirectProduct.left (map_mul s g k)
    rw [SemidirectProduct.mul_left, hr g] at this
    have h2 := congrFun this ((g * k) • x)
    rw [hl] at h2
    rw [h2, Pi.mul_apply, key, mul_smul, hl, inv_smul_smul, hl]
