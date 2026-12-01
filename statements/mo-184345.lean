import Mathlib

/-!
# Two isomorphic Gelfand triplets, is there a problem?

Source: https://mathoverflow.net/questions/184345
-/
namespace OMA.S_mo_184345

/-- The pivot functional on `V` induced by `a : H` using the embedding `i`. -/
noncomputable def pivot {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (i : V →L[ℝ] H) (a : H) : V →L[ℝ] ℝ :=
  ((innerSL ℝ) a).comp i

/-- Proposed cross-triple pairing compatibility, even assuming that the map on
    dual spaces really is the pullback. Inside a single triple the pivot formula
    itself does not require any such compatibility. -/
theorem main :
    ∀ (V₁ V₂ H₁ H₂ : Type)
      [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [CompleteSpace V₁]
      [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [CompleteSpace V₂]
      [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
      [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
      (i₁ : V₁ →L[ℝ] H₁) (i₂ : V₂ →L[ℝ] H₂),
      Function.Injective i₁ → DenseRange i₁ → Function.Injective i₂ → DenseRange i₂ →
      ∀ (FV : V₁ →L[ℝ] V₂) (FH : H₁ →L[ℝ] H₂)
        (D : (V₂ →L[ℝ] ℝ) →L[ℝ] (V₁ →L[ℝ] ℝ)),
      Function.Bijective FV → Function.Bijective FH → Function.Bijective D →
      (∀ φ x, D φ x = φ (FV x)) →
      ∀ (a : H₂) (b : V₁), D (pivot i₂ a) b = inner ℝ a (FH (i₁ b)) := by sorry

end OMA.S_mo_184345
