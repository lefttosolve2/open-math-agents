import Mathlib

/-!
# Simplicial approximation theorem for infinite simplicial complexes, with suitable hypotheses?

Source: https://mathoverflow.net/questions/503574
Credit: @bufoproover

Let K and L be connected simplicial complexes, with no finiteness restriction
imposed; the source mentions uniform local finiteness as optional. Give their
realizations the standard PL metric. Here the standard Euclidean simplex is
the convex hull of the coordinate unit vectors with the Euclidean metric,
and the PL distance is the infimum of the lengths of finite chains whose
consecutive points lie in a common simplex.

Let f : |K| → |L| be continuous for these metrics. Suppose there is a
nonnegative real constant C such that d(f(x), f(y)) ≤ C (1 + d(x, y)) for
all x and y in |K|. Is it true that, for every real ε > 0, there are natural
numbers n and m and a simplicial map from the n-th barycentric subdivision
of K to the m-th barycentric subdivision of L whose realization is at
supremum distance strictly less than ε from f? The source conjectures yes.

Subdivision number zero leaves the complex unchanged. Each subdivision
uses the barycenters of nonempty faces, with simplices given by nonempty
chains of faces under inclusion. A simplicial map sends vertices to
vertices and each face to a face, allowing vertices to be identified.
Its realization extends the vertex map affinely on each subdivided
simplex. The subdivided realizations are identified with the original
realizations, and the supremum is over all points of |K| using the
original PL distance on |L|.
-/

namespace OMA.S_mo_503574

open Geometry
open scoped BigOperators NNReal ENNReal

noncomputable def standardComplex {V : Type*} (K : AbstractSimplicialComplex V) :
    Geometry.SimplicialComplex ℝ (V →₀ ℝ) := by
  classical
  exact Geometry.SimplicialComplex.onFinsupp K.toPreAbstractSimplicialComplex

abbrev Realization {V : Type*} (K : AbstractSimplicialComplex V) :=
  {x : V →₀ ℝ // ∃ s ∈ (standardComplex K).faces,
    x ∈ convexHull ℝ (↑s : Set (V →₀ ℝ))}

noncomputable def segmentLength {V : Type*} (x y : V →₀ ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt ((x - y).sum fun _ a => a ^ 2))

noncomputable def plEDist {V : Type*} (K : AbstractSimplicialComplex V)
    (x y : Realization K) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ (k : ℕ) (p : Fin (k + 1) → Realization K),
    p 0 = x ∧ p (Fin.last k) = y ∧
    (∀ i : Fin k, ∃ s ∈ (standardComplex K).faces,
      (p i.castSucc).val ∈ convexHull ℝ (↑s : Set (V →₀ ℝ)) ∧
      (p i.succ).val ∈ convexHull ℝ (↑s : Set (V →₀ ℝ))) ∧
    r = ∑ i : Fin k, segmentLength (p i.castSucc).val (p i.succ).val}

def plTopology {V : Type*} (K : AbstractSimplicialComplex V) :
    TopologicalSpace (Realization K) :=
  TopologicalSpace.generateFrom {U | ∃ (x : Realization K) (r : ℝ≥0∞),
    U = {y : Realization K | plEDist K x y < r}}

noncomputable def barycentricStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set (Finset E)) : Set (Finset E) := by
  classical
  exact {t | ∃ c : Finset (Finset E),
    c.Nonempty ∧ (∀ s ∈ c, s ∈ S) ∧
    (∀ a ∈ c, ∀ b ∈ c, a ⊆ b ∨ b ⊆ a) ∧
    t = c.image (fun s => s.centroid ℝ (id : E → E))}

noncomputable def subdivisionFaces {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set (Finset E)) : ℕ → Set (Finset E)
  | 0 => S
  | n + 1 => barycentricStep (subdivisionFaces S n)

def IsSimplicialRealization {V W : Type*} {K : AbstractSimplicialComplex V}
    {L : AbstractSimplicialComplex W} (n m : ℕ)
    (h : Realization K → Realization L) : Prop := by
  classical
  let S := subdivisionFaces (standardComplex K).faces n
  let T := subdivisionFaces (standardComplex L).faces m
  exact ∃ g : (V →₀ ℝ) → (W →₀ ℝ),
    (∀ s ∈ S, s.image g ∈ T) ∧
    ∀ s ∈ S, ∀ w : (V →₀ ℝ) → ℝ,
      (∀ v ∈ s, 0 ≤ w v) → (∑ v ∈ s, w v) = 1 →
      ∀ x : Realization K,
        x.val = s.affineCombination ℝ (id : (V →₀ ℝ) → (V →₀ ℝ)) w →
        (h x).val = s.affineCombination ℝ g w

theorem main :
    ∀ {V W : Type*} (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W),
      @ConnectedSpace (Realization K) (plTopology K) →
      @ConnectedSpace (Realization L) (plTopology L) →
      ∀ f : Realization K → Realization L,
        @Continuous (Realization K) (Realization L) (plTopology K) (plTopology L) f →
        (∃ C : ℝ≥0, ∀ x y : Realization K,
          plEDist L (f x) (f y) ≤ (C : ℝ≥0∞) * (1 + plEDist K x y)) →
        ∀ ε : ℝ, 0 < ε →
          ∃ (n m : ℕ) (h : Realization K → Realization L),
            IsSimplicialRealization n m h ∧
            (⨆ x : Realization K, plEDist L (f x) (h x)) < ENNReal.ofReal ε := by
  sorry

end OMA.S_mo_503574
