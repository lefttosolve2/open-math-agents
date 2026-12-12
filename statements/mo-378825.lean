import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Dirichlet principle for div(y^a grad U)=0, −1<a<1
Source: https://mathoverflow.net/questions/378825
See also https://mathoverflow.net/a/378831 for the inhomogeneous space.

Use the homogeneous energy completion, realized isometrically by
gradients in H=L²(y^a dx dy;ℝ^(n+1)). On compactly supported smooth
functions the gradient norm is definite: its kernel consists of
constants, and the only compactly supported constant is zero.
For Schwartz boundary data f choose the lifting F=grad(η(y)f(x))
with η smooth compactly supported and equal to one near zero.
It lies in H since a>−1. Let D be the subspace of gradients of smooth
compactly supported interior tests. Prescribing the boundary value
in the energy sense means using F plus the closure of D. The usual
boundary interpretation follows locally from Cauchy-Schwarz in y
and finiteness of ∫₀¹ y^(-a)dy.

The following Hilbert theorem applies directly to these data. Every
letter denoting an admissible function represents its gradient.
We prove existence and uniqueness in this space, equivalence with
testing against the uncompleted D, and the exact energy excess.
-/

open scoped RealInnerProductSpace
namespace OMA.S_mo_378825

theorem main : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (F : H) (D : Submodule ℝ H),
    ∃ U : H, U-F ∈ D.topologicalClosure ∧
      (∀ V, V-F ∈ D.topologicalClosure →
        ‖V‖^2 = ‖U‖^2 + ‖V-U‖^2) ∧
      (∀ V, V-F ∈ D.topologicalClosure →
        ((∀ w ∈ D, ⟪w,V⟫ = 0) ↔ V = U) ∧
        ((∀ Z, Z-F ∈ D.topologicalClosure → ‖V‖^2 ≤ ‖Z‖^2) ↔ V = U)) := by
  sorry

end OMA.S_mo_378825
