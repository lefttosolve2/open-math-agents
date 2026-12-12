import Mathlib

/-!
# When does an algebraic vector field integrate to a multiplicative action?
Source: https://mathoverflow.net/questions/151345 (user36931)
Credit: @asternberg

Use the Atiyah sequence of a very ample line bundle to lift the
vector field to a first-order operator on sections. Require a stable
finite-dimensional embedding system with semisimple operator and
integral eigenvalue differences. Test the infinitesimal action on
the ideals of both the closure and the boundary. On every homogeneous
piece it is diagonal with integer weights after a scalar shift.
Here is the integration step, with repeated weights allowed.
-/
namespace OMA.S_mo_151345
def stable {ι : Type} (U : Submodule ℂ (ι → ℂ)) (w : ι → ℂ) : Prop :=
  ∀ x ∈ U, (fun i => w i*x i) ∈ U
theorem main : ∀ (ι : Type) [Fintype ι] (U : Submodule ℂ (ι → ℂ)) (w : ι → ℤ),
    stable U (fun i => (w i:ℂ)) →
    (∀ t : ℂ, t ≠ 0 → stable U (fun i => t^(w i))) ∧
    (∀ a : ℤ, ∀ x ∈ U, (fun i => if w i = a then x i else 0) ∈ U) := by
  sorry
end OMA.S_mo_151345
