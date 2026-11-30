import Mathlib

/-!
# Failure of the Białynicki–Birula decomposition without completeness

https://mathoverflow.net/questions/93229

The smooth affine curve xy = 1, acted on by the complex multiplicative group,
answers the question in the negative. The action is regular in the affine
coordinates t, t⁻¹, x, y and has a finite fixed locus. Neither family of
attracting sets covers the curve: no point has an orbit limit in the curve
as t tends to zero or as t⁻¹ tends to zero.
-/

open Filter Set Topology

namespace OMA.S_mo_93229

abbrev Hyperbola := {p : ℂ × ℂ // p.1 * p.2 = 1}

/-- Use the affine embedding of the group as the hyperbola (t, t⁻¹). -/
def RegularAction (a : MulAction ℂˣ Hyperbola) : Prop :=
  ∃ f g : MvPolynomial (Fin 4) ℂ, ∀ (t : ℂˣ) (p : Hyperbola),
    let z : Fin 4 → ℂ := ![↑t, ↑(t⁻¹), p.val.1, p.val.2]
    (letI := a; (t • p).val) = (MvPolynomial.eval z f, MvPolynomial.eval z g)

noncomputable def parameter (t : ℂ) : ℂˣ :=
  if h : t = 0 then 1 else Units.mk0 t h

theorem main :
    ∃ a : MulAction ℂˣ Hyperbola,
      RegularAction a ∧
      (letI := a; {p : Hyperbola | ∀ t : ℂˣ, t • p = p}.Finite) ∧
      (letI := a; ∀ (p q : Hyperbola) (e : Bool),
        ¬ Tendsto (fun t : ℂ => ((if e then parameter t else (parameter t)⁻¹) • p).val)
          (𝓝[≠] 0) (𝓝 q.val)) := by
  sorry

end OMA.S_mo_93229
