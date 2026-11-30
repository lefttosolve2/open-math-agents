import Mathlib

/-!
# Divergence along a direction and closed reductive orbits

MathOverflow 237722 asks whether divergence of the squared norm along
one imaginary Lie algebra direction forces a complex reductive orbit to be closed.
https://mathoverflow.net/questions/237722

We work in the linear representation, with the compact real form acting by isometries.
The complexification is expressed by its polar decomposition.
-/

namespace OMA.S_mo_237722

open Filter

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The matrix Lie algebra of the compact form, characterized by one-parameter groups. -/
def compactLie (K : Subgroup (V →L[ℂ] V)ˣ) (X : V →L[ℂ] V) : Prop :=
  ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • X) ∈
    (fun k : K => (k.val : V →L[ℂ] V)) '' Set.univ

/-- A compact unitary subgroup and its complexification in the representation. -/
def compactForm (K G : Subgroup (V →L[ℂ] V)ˣ) : Prop :=
  IsCompact (Set.range fun k : K => (k.val : V →L[ℂ] V)) ∧
    (∀ (k : K) (v : V), ‖(k.val : V →L[ℂ] V) v‖ = ‖v‖) ∧
    Set.range (fun g : G => (g.val : V →L[ℂ] V)) =
      {A | ∃ (k : K) (X : V →L[ℂ] V), compactLie K X ∧
        A = (k.val : V →L[ℂ] V) * NormedSpace.exp (Complex.I • X)}

theorem main :
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      (K G : Subgroup (V →L[ℂ] V)ˣ), compactForm K G →
      ∀ v : V, (∃ X : V →L[ℂ] V, compactLie K X ∧
        Tendsto (fun t : ℝ => ‖NormedSpace.exp ((Complex.I * t) • X) v‖ ^ 2) atTop atTop) →
      IsClosed (Set.range fun g : G => (g.val : V →L[ℂ] V) v) := by
  sorry

end OMA.S_mo_237722
