import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Open convex PL subsets of Euclidean space

MathOverflow question 104379
https://mathoverflow.net/questions/104379/are-open-convex-pl-subsets-of-rn-pl-homeomorphic-to-rn
Credit: @deepqntm
-/

namespace OMA.S_mo_104379

private abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Local finiteness is relative to the subset, so simplices can accumulate at
its omitted boundary. -/
private def Triangulates {n : ℕ} (K : Geometry.SimplicialComplex ℝ (Euclidean n))
    (U : Set (Euclidean n)) : Prop :=
  K.space = U ∧
    LocallyFinite (fun s : K.faces => {x : U | (x : Euclidean n) ∈ convexHull ℝ (s.val : Set _)})

/-- A map on a Euclidean subset is PL if it is affine on every simplex of a
locally finite geometric triangulation of that subset. -/
private def IsPiecewiseLinear {n : ℕ} {U : Set (Euclidean n)} (f : U → Euclidean n) : Prop :=
  ∃ K : Geometry.SimplicialComplex ℝ (Euclidean n), Triangulates K U ∧
    ∀ s ∈ K.faces, ∃ A : Euclidean n →ᵃ[ℝ] Euclidean n,
      ∀ x : U, (x : Euclidean n) ∈ convexHull ℝ (s : Set _) → f x = A x

/-- Is every nonempty open convex PL subset of Euclidean space PL homeomorphic
to the entire space? The PL structure is the one induced by geometric
triangulations in the ambient Euclidean space. -/
theorem main :
    ∀ (n : ℕ) (U : Set (Euclidean n)), U.Nonempty → IsOpen U → Convex ℝ U →
      (∃ K : Geometry.SimplicialComplex ℝ (Euclidean n), Triangulates K U) →
      ∃ h : U ≃ₜ Euclidean n, IsPiecewiseLinear h ∧
        IsPiecewiseLinear (fun x : (Set.univ : Set (Euclidean n)) => (h.symm x : Euclidean n)) := by
  sorry

end OMA.S_mo_104379
