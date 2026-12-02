import OMAStatements.S_mo_460268
import Mathlib
open scoped commutatorElement in
theorem OMA.solution : type_of% @OMA.S_mo_460268.main := by
  intro k G V _ _ _ _ ρ g φ D
  have h1 : ∀ v : V,
      ⁅SemidirectProduct.inr (φ := φ) g, SemidirectProduct.inl (φ := φ) (Multiplicative.ofAdd v)⁆ =
        SemidirectProduct.inl (φ := φ) (Multiplicative.ofAdd (ρ g v - v)) := by
    intro v
    rw [commutatorElement_def]
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.left_inl, SemidirectProduct.left_inr, SemidirectProduct.inv_right, SemidirectProduct.right_inl, SemidirectProduct.right_inr, SemidirectProduct.mul_right]
      simp [φ, OMA.S_mo_460268.action]
      rw [div_eq_mul_inv]
    · rw [SemidirectProduct.right_inl]
      simp [SemidirectProduct.mul_right, SemidirectProduct.inv_right, SemidirectProduct.right_inl, SemidirectProduct.right_inr]
  have h2 : Submodule.span k (Set.range fun v : V => ρ g v - v) = D.range := by
    have : (Set.range fun v : V => ρ g v - v) = (D.range : Set V) := by
      ext x; simp [D]
    rw [this]; exact Submodule.span_eq _
  refine ⟨h1, h2, fun v => ?_⟩
  rw [Submodule.Quotient.eq]
  exact ⟨v, by simp [D]⟩
