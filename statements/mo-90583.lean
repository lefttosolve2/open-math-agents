import Mathlib

/-!
# Finite-dimensional subcoalgebras of algebraic quantum groups

Source https://mathoverflow.net/questions/90583

Delvaux and Van Daele, *Algebraic quantum groups II. Constructions and examples*
(https://arxiv.org/abs/1002.3751), describe the algebraic quantum group of
finitely supported complex functions on a discrete group G. Its algebra
has pointwise multiplication, and its multiplier coproduct is the function
`Δ(f)(x,y) = f(x*y)` on `G × G`. The invariant integrals are counting sums.
The slices in the statement are the standard slices by point evaluations:
each evaluation is the counting integral after multiplication by the point mass.

For the ordinary fundamental theorem, every element lies in a finite-dimensional
space stable under the slices of the coproduct. The corresponding universal
assertion for algebraic quantum groups has the following necessary consequence
on this family. Here the proposed finite-dimensional space can even extend into
the multiplier algebra, the space of all functions on G.
-/

namespace OMA.S_mo_90583

/-- The coproduct of the discrete-group function algebra in multiplier coordinates. -/
def coproduct {G : Type} [Group G] (f : G → ℂ) (x y : G) : ℂ :=
  f (x * y)

theorem main :
    ∀ (G : Type) [Group G], ∀ f : G →₀ ℂ,
      ∃ W : Submodule ℂ (G → ℂ), Module.Finite ℂ W ∧ (⇑f) ∈ W ∧
        ∀ w ∈ W, ∀ g : G, (fun x => coproduct w x g) ∈ W ∧
          (fun x => coproduct w g x) ∈ W := by sorry

end OMA.S_mo_90583
