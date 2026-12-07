import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Topology.Instances.Real.Lemmas

namespace OMA.S_mo_352267

/-- A configuration `x : Fin n -> Fin d -> R` realizes a full-dimensional convex `d`-polytope on
`n` labelled vertices if its affine span is all of `Fin d -> R`, its points are pairwise distinct,
and no point lies in the convex hull of the remaining points. -/
def IsLabelledPolytope {n d : ℕ} (x : Fin n → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range x) = ⊤ ∧ Function.Injective x ∧
    ∀ i : Fin n, x i ∉ convexHull ℝ (x '' {j : Fin n | j ≠ i})

/-- A vertex subset `F : Finset (Fin n)` is a face of the polytope realized by `x` if some linear
functional obeys the upper bound `alpha` on every vertex and attains `alpha` precisely on `F`
(the zero functional gives both the empty face and the improper face `Finset.univ`). -/
def IsPolytopeFace {n d : ℕ} (x : Fin n → Fin d → ℝ) (F : Finset (Fin n)) : Prop :=
  ∃ (φ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (α : ℝ),
    (∀ i : Fin n, φ (x i) ≤ α) ∧ ∀ i : Fin n, i ∈ F ↔ φ (x i) = α

/-- The labelled combinatorial type (vertex-face incidence system) of `x`. -/
def faceLattice {n d : ℕ} (x : Fin n → Fin d → ℝ) : Set (Finset (Fin n)) :=
  {F : Finset (Fin n) | IsPolytopeFace x F}

/-- A realized labelled polytope `x` is simplicial if every proper face is affinely independent. -/
def IsSimplicialPolytope {n d : ℕ} (x : Fin n → Fin d → ℝ) : Prop :=
  ∀ F : Finset (Fin n), IsPolytopeFace x F → F ≠ Finset.univ →
    AffineIndependent ℝ (fun i : {j : Fin n // j ∈ F} => x i.1)

/-- The set of all combinatorial types of full-dimensional convex `d`-polytopes on `n` labelled
vertices. -/
def labelledPolytopeTypes (n d : ℕ) : Set (Set (Finset (Fin n))) :=
  {L : Set (Finset (Fin n)) |
    ∃ x : Fin n → Fin d → ℝ, IsLabelledPolytope x ∧ faceLattice x = L}

/-- The set of all combinatorial types of simplicial full-dimensional convex `d`-polytopes on `n`
labelled vertices. -/
def labelledSimplicialTypes (n d : ℕ) : Set (Set (Finset (Fin n))) :=
  {L : Set (Finset (Fin n)) |
    ∃ x : Fin n → Fin d → ℝ,
      IsLabelledPolytope x ∧ IsSimplicialPolytope x ∧ faceLattice x = L}

/-- The number `c(n, d)` of combinatorial types of full-dimensional convex `d`-polytopes on `n`
labelled vertices. -/
noncomputable def c (n d : ℕ) : ℕ :=
  (labelledPolytopeTypes n d).ncard

/-- The number `c_s(n, d)` of combinatorial types of simplicial full-dimensional convex
`d`-polytopes on `n` labelled vertices. -/
noncomputable def cs (n d : ℕ) : ℕ :=
  (labelledSimplicialTypes n d).ncard

/-- Does the proportion `c_s(d + 3, d) / c(d + 3, d)` of combinatorial types of simplicial
`d`-polytopes among all full-dimensional convex `d`-polytopes on `d + 3` labelled vertices converge
to `0` as `d -> infty` (Guillermo Pineda-Villavicencio, MathOverflow question 352267, clarified
with M. Winter). -/
theorem main :
    Filter.Tendsto (fun d : ℕ => (cs (d + 3) d : ℝ) / (c (d + 3) d : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_352267
