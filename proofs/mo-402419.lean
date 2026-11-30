import OMAStatements.S_mo_402419
import Mathlib.Tactic

-- Problem: A ⋊ ℤ/2 with inversion is abelian iff A has exponent ≤ 2 (MathOverflow 402419)
-- Credit: @yhay81
-- inl a * inr g and inr g * inl a have left components a and a⁻¹; conversely if a⁻¹ = a the
-- action is trivial and the product is a direct product of abelian groups.

theorem OMA.solution : type_of% @OMA.S_mo_402419.main := by
  intro A _ φ hφ
  have hact : ∀ b : A, φ (Multiplicative.ofAdd 1) b = b⁻¹ := fun b => by rw [hφ]; rfl
  constructor
  · intro h a
    have e := congrArg SemidirectProduct.left
      (h (SemidirectProduct.inl a) (SemidirectProduct.inr (Multiplicative.ofAdd 1)))
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.left_inr, SemidirectProduct.right_inl, SemidirectProduct.right_inr,
      map_one, mul_one, one_mul, hact] at e
    rw [mul_eq_one_iff_eq_inv]
    exact e
  · intro h x y
    have hinv : ∀ b : A, b⁻¹ = b := fun b => (eq_inv_of_mul_eq_one_left (h b)).symm
    have htriv : ∀ (g : Multiplicative (ZMod 2)) (b : A), φ g b = b := by
      intro g b
      have hg : g = 1 ∨ g = Multiplicative.ofAdd 1 := by revert g; decide
      rcases hg with rfl | rfl
      · simp
      · rw [hact, hinv]
    ext
    · simp only [SemidirectProduct.mul_left, htriv]; exact mul_comm x.left y.left
    · simp only [SemidirectProduct.mul_right]; exact mul_comm x.right y.right
