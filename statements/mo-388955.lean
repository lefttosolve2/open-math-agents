import Mathlib

/-!
# Mazur-Ulam bases in finite-dimensional Banach spaces

Definition: a basis `e₁, …, eₙ` of a finite-dimensional real Banach space `X` is Mazur-Ulam if
all the vectors `eᵢ` have norm one and every self-isometry `f : S_X → S_X` of the unit sphere
`S_X = {x ∈ X : ‖x‖ = 1}` that does not move the basis vectors is the identity map of `S_X`.

Claim (Problem 1, stated in the affirmative): every finite-dimensional real Banach space has a
Mazur-Ulam basis.

Source: https://mathoverflow.net/questions/388955/mazur-ulam-bases-in-finite-dimensional-banach-spaces

-- Credit: @max-otc
-/

namespace OMA.S_mo_388955

/-- A basis is Mazur-Ulam if its vectors have norm one and every self-isometry of the unit sphere
fixing the basis vectors is the identity on the unit sphere. -/
def IsMazurUlam {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type}
    (e : Module.Basis ι ℝ X) : Prop :=
  (∀ i : ι, ‖e i‖ = 1) ∧
    ∀ f : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1,
      Isometry f →
      (∀ x : Metric.sphere (0 : X) 1, (∃ i : ι, (x : X) = e i) → f x = x) →
      ∀ x, f x = x

/-- Problem 1: every finite-dimensional real Banach space has a Mazur-Ulam basis. -/
theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
      ∃ e : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X, IsMazurUlam e := by
  sorry

end OMA.S_mo_388955
