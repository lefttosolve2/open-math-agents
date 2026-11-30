import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# A standard Hilbert-space counterexample to the backward-shift projection question

Source: https://mathoverflow.net/questions/301691 (ABB).
Use the concrete Baer star ring of bounded operators on complex square-summable sequences.
The displayed coordinate identities specify the standard unilateral shift in its usual
orthonormal basis. In this ring the left support is represented by the closed range
(the closure of the range), meets of projections by intersections of closed subspaces,
and an orthogonal projection of rank one is finite. Thus a nonzero meet below
answers the question negatively, even in a type I von Neumann algebra.
-/

namespace OMA.S_mo_301691

noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

theorem main : ∃ S q : H →L[ℂ] H,
    (∀ x : H, S x 0 = 0 ∧ ∀ k : ℕ, S x (k+1) = x k) ∧
    S.adjoint * S = 1 ∧
    (∃ e : ℕ → H, Orthonormal ℂ e ∧
      (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤ ∧
      ∀ n, S (e n) = e (n+1)) ∧
    IsStarProjection q ∧ Module.finrank ℂ q.range = 1 ∧
    (⨅ n : ℕ, ((S.adjoint ^ (n+1) * q).range).topologicalClosure) ≠ ⊥ := by
  sorry

end OMA.S_mo_301691
