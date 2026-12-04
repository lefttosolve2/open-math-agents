import Mathlib

/-!
# MathOverflow 200264: Does a polytope have a self-indexing shelling?

Source: https://mathoverflow.net/questions/200264
Credit: @YevhenDiachenko0

The question: can a simplicial polytope fail to have a self-indexing shelling, i.e. a shelling of
its boundary complex whose restriction sets have cardinalities 0,1,...,1,2,...,2,3,... in that
order (non-decreasing)? We state that such a polytope exists, already in dimension 3.

Conventions. The polytope is `conv (range P)` for points `P : Fin n → ℝ³` (coordinates
`Fin 3 → ℝ`). A face is given by its vertex set `F`, cut out exactly by a supporting plane
`c · x ≤ b`. `P` lists the vertices of a simplicial 3-polytope: `P` is injective, every `P i` is
a vertex, the points do not lie in a plane, and every proper face has at most 3 vertices (for a
3-polytope: every facet is a triangle). The facets are then the faces with exactly 3 vertices.
A shelling (Ziegler's definition for simplicial complexes) is an ordering `s 0, ..., s (N-1)` of
all facets such that for `i < j` there are `k < j` and `v ∈ s j` with
`s i ∩ s j ⊆ s j \ {v} ⊆ s k`. The restriction set of `s j` is
`{v ∈ s j : s j \ {v} ⊆ s i for some i < j}`; the shelling is self-indexing when the sizes of the
restriction sets are monotone in `j`.
-/

namespace OMA.S_mo_200264

/-- `F` is the vertex set of a face of `conv (range P)`: a supporting plane meets the points
exactly in `F`. -/
def IsFace {n : ℕ} (P : Fin n → Fin 3 → ℝ) (F : Finset (Fin n)) : Prop :=
  ∃ c : Fin 3 → ℝ, ∃ b : ℝ, (∀ i, ∑ k, c k * P i k ≤ b) ∧ ∀ i, (∑ k, c k * P i k = b ↔ i ∈ F)

/-- `P` lists the vertices of a simplicial 3-dimensional polytope. -/
def IsSimplicial3Polytope {n : ℕ} (P : Fin n → Fin 3 → ℝ) : Prop :=
  Function.Injective P ∧ (∀ i, IsFace P {i}) ∧
  (∀ (c : Fin 3 → ℝ) (b : ℝ), (∀ i, ∑ k, c k * P i k = b) → c = 0) ∧
  ∀ F, IsFace P F → F ≠ Finset.univ → F.card ≤ 3

/-- The facets of a simplicial 3-polytope: the faces with exactly three vertices. -/
def IsFacet {n : ℕ} (P : Fin n → Fin 3 → ℝ) (F : Finset (Fin n)) : Prop :=
  IsFace P F ∧ F.card = 3

/-- `s` is a shelling of the boundary complex of the polytope. -/
def IsShelling {n N : ℕ} (P : Fin n → Fin 3 → ℝ) (s : Fin N → Finset (Fin n)) : Prop :=
  Function.Injective s ∧ (∀ j, IsFacet P (s j)) ∧ (∀ F, IsFacet P F → ∃ j, s j = F) ∧
  ∀ i j : Fin N, i < j →
    ∃ k, k < j ∧ ∃ v ∈ s j, s i ∩ s j ⊆ (s j).erase v ∧ (s j).erase v ⊆ s k

/-- The restriction set of the `j`-th facet of the ordering `s`. -/
def restriction {n N : ℕ} (s : Fin N → Finset (Fin n)) (j : Fin N) : Finset (Fin n) :=
  (s j).filter (fun v => ∃ i, i < j ∧ (s j).erase v ⊆ s i)

theorem main : ∃ n : ℕ, ∃ P : Fin n → Fin 3 → ℝ, IsSimplicial3Polytope P ∧
    ∀ (N : ℕ) (s : Fin N → Finset (Fin n)), IsShelling P s →
      ¬ Monotone (fun j => (restriction s j).card) := by
  sorry

end OMA.S_mo_200264
