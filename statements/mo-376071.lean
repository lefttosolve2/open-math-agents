import Mathlib

/-!
# Classifying convex monohedra, including the non-isohedral ones

Source: https://mathoverflow.net/questions/376071 (RavenclawPrefect)
Credit: @asternberg

We address the mathematical classification underlying the request for
examples and impossibility results. A uniform catalogue gives all labelled
face lattices admitting a convex realization in three dimensions with
congruent facets. It lists separately the ones admitting an isohedral
realization and the ones admitting a non-isohedral realization. A second
output describes all shapes in each class by finite Boolean combinations
of integer polynomial sign conditions in any prescribed squared distances.
One can prescribe just the distances in one face, or the whole distance
matrix for classification up to labelled congruence.

The polyhedron is the convex hull of n distinct exposed points affinely
spanning real three-space. An affine form vanishing on exactly the labels
of a face and positive elsewhere exposes that face. The table lists all
faces including empty and full. Sublists fix an order without duplicates.
Facets are maximal proper faces. Coordinates beyond column 2 are ignored.

Euclidean congruences are expressed as distance-preserving correspondences
between vertex sets, onto on both sides. Zero distance and distinctness make
each correspondence a bijection. Such congruences of finite point sets
extend to Euclidean isometries. For monohedra compare facets on their own.
For isohedra require a congruence of the entire vertex set taking the first
facet to the second. Reflections are included.
-/

namespace OMA.S_mo_376071

abbrev ArrayR := ℕ → ℕ → ℝ
abbrev Family := List (List ℕ)
abbrev Pairs := List (ℕ × ℕ)

noncomputable def aff (d : ℕ) (p : ArrayR) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  a d + ((List.range d).map fun j => p i j * a j).sum

def spans (d n : ℕ) (p : ArrayR) : Prop :=
  ∀ a, (∀ i ∈ List.range n, aff d p a i = 0) → ∀ j ∈ List.range (d+1), a j = 0

def exposed (n : ℕ) (p : ArrayR) (A : List ℕ) : Prop :=
  ∃ a, ∀ i ∈ List.range n, if i ∈ A then aff 3 p a i = 0 else 0 < aff 3 p a i

def convexSolid (n : ℕ) (F : Family) (p : ArrayR) : Prop :=
  spans 3 n p ∧ (∀ i ∈ List.range n, exposed n p [i]) ∧
    ∀ A ∈ (List.range n).sublists, A ∈ F ↔ exposed n p A

def facets (n : ℕ) (F : Family) : Family :=
  F.filter fun A => decide (A.length < n) && !(F.any fun B =>
    decide (A.length < B.length) && decide (B.length < n) &&
      A.all fun i => B.any fun j => decide (i = j))

noncomputable def distSq (p : ArrayR) (i j : ℕ) : ℝ :=
  ((List.range 3).map fun k => (p i k - p j k) ^ 2).sum

def carries (p : ArrayR) (S T A B : List ℕ) : Prop :=
  ∃ R ∈ (S.product T).sublists,
    (∀ i ∈ S, ∃ z ∈ R, z.1 = i) ∧ (∀ j ∈ T, ∃ z ∈ R, z.2 = j) ∧
    (∀ z ∈ R, z.1 ∈ A ↔ z.2 ∈ B) ∧
    ∀ z ∈ R, ∀ w ∈ R, distSq p z.1 w.1 = distSq p z.2 w.2

def monohedral (n : ℕ) (F : Family) (p : ArrayR) : Prop :=
  ∀ A ∈ facets n F, ∀ B ∈ facets n F, carries p A B A B

def isohedral (n : ℕ) (F : Family) (p : ArrayR) : Prop :=
  ∀ A ∈ facets n F, ∀ B ∈ facets n F, carries p (List.range n) (List.range n) A B

def realizes (n : ℕ) (F : Family) (iso : Bool) (p : ArrayR) : Prop :=
  convexSolid n F p ∧ monohedral n F p ∧ (isohedral n F p ↔ iso = true)

/-- A polynomial is a sum of monomials with exponent vectors and signed
integer coefficients (positive part minus negative part). A test is a
disjunction of conjunctions of sign tests, using codes 0, 1, 2 for zero,
positive and negative. Variable k reads the prescribed squared distance
between the two labels encoded by the first component of Nat.unpair k. -/
abbrev Poly := List (List ℕ × ℕ × ℕ)
abbrev Test := List (List (Poly × ℕ))

def parameter (δ : ArrayR) (k : ℕ) : ℝ :=
  δ k.unpair.1.unpair.1 k.unpair.1.unpair.2

noncomputable def value (δ : ArrayR) (P : Poly) : ℝ :=
  (P.map fun t => ((t.2.1 : ℝ) - t.2.2) *
    ∏ i ∈ Finset.range t.1.length, (parameter δ i) ^ (t.1.getD i 0)).sum

def passes (δ : ArrayR) (code : Test) : Prop :=
  ∃ c ∈ code, ∀ l ∈ c,
    (if value δ l.1 = 0 then 0 else if 0 < value δ l.1 then 1 else 2 : ℕ) = l.2

theorem main :
    (∃ catalogue : ℕ × Bool → List Family, Primrec catalogue ∧
      ∀ n iso F, F ∈ catalogue (n,iso) ↔
        F ∈ (List.range n).sublists.sublists ∧ ∃ p, realizes n F iso p) ∧
    (∃ classify : ℕ × Family × Bool × Pairs → Test, Primrec classify ∧
      ∀ n F iso D, F ∈ (List.range n).sublists.sublists →
        D ⊆ (List.range n).product (List.range n) →
        ∀ δ, passes δ (classify (n,F,iso,D)) ↔
          ∃ p, realizes n F iso p ∧ ∀ z ∈ D, distSq p z.1 z.2 = δ z.1 z.2) := by
  sorry

end OMA.S_mo_376071
