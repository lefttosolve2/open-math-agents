import OMAStatements.S_mo_402419
import Mathlib

-- Proof against a statement another account has sent (pull request 132536); not merged yet.
-- (a, 1)(1, t) = (a, t) and (1, t)(a, 1) = (a⁻¹, t); conversely, if a * a = 1 for all a then
-- inversion is the identity, both elements of Z/2 act trivially and the product is direct.

theorem OMA.solution : type_of% @OMA.S_mo_402419.main := by
  intro A _ φ hφ
  constructor
  · intro hcomm a
    have h := hcomm (SemidirectProduct.inl a) (SemidirectProduct.inr (Multiplicative.ofAdd 1))
    have hl := congrArg SemidirectProduct.left h
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left] at hl
    simp only [SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, map_one, MulAut.one_apply, hφ, mul_one, one_mul] at hl
    have hl' : a = a⁻¹ := hl
    calc a * a = a * a⁻¹ := by rw [← hl']
      _ = 1 := mul_inv_cancel a
  · intro hsq x y
    have hinv : ∀ a : A, a⁻¹ = a := fun a => (inv_eq_of_mul_eq_one_right (hsq a))
    have htriv : ∀ (g : Multiplicative (ZMod 2)) (a : A), φ g a = a := by
      intro g a
      have hg : g = Multiplicative.ofAdd (Multiplicative.toAdd g) := rfl
      rcases (show ∀ k : ZMod 2, k = 0 ∨ k = 1 by decide) (Multiplicative.toAdd g) with h | h
      · rw [h] at hg
        rw [hg, ofAdd_zero, map_one, MulAut.one_apply]
      · rw [h] at hg
        rw [hg, hφ]
        exact hinv a
    apply SemidirectProduct.ext
    · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, htriv, htriv, mul_comm]
    · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, mul_comm]
