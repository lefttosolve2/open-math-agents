import Mathlib

/-!
# Orthogonal bundles with values in a line bundle vs. reductions of structure group to $O(n)$

Source: https://mathoverflow.net/questions/456808 (Hajime_Saito, 20 October 2023)
Credit: @sobrien032

"Can one say that the orthogonal forms with values in $L$ correspond to $O(n)$-reductions of $Fr(E)$?"

`main` states the affirmative answer for every smooth projective complex variety, every rank
and holomorphic vector bundle of that rank, and every fixed holomorphic line bundle.

* A variety is taken in the usual irreducible, reduced sense. An embedding in some finite
  complex projective space presents it by its homogeneous equations. Its affine cone is
  given the reduced structure, and its vanishing ideal is prime. Projective points are
  the nonzero vectors in the cone modulo nonzero complex scaling. Smoothness is expressed
  by complex submanifold charts on the punctured cone. On each standard projective chart
  this cone is the product of the affine chart of the variety with `ℂˣ`, so this is the
  smoothness condition for the projective variety.
* Opens downstairs are represented by relatively open saturated subsets of the punctured
  cone. Scalar coordinate functions are holomorphic if they locally extend to holomorphic
  functions on the ambient complex vector space. This is intrinsic holomorphy on the
  smooth cone, and scale invariance makes these functions descend to the projective open.
* Bundles are presented by holomorphic changes of coordinates on an arbitrary open cover.
  The transition from chart `i` to chart `j` multiplies a column of coordinates by the
  transition matrix `j i`. The normalization and cocycle equations give the usual gluing
  of a holomorphic bundle. A line bundle is rank one. The rank parameter ranges over `ℕ`.
* A form is given by its Gram matrices on the common refinement of the two bundle covers.
  Transposition is ordinary transposition over `ℂ`, so the forms are complex bilinear
  and symmetric. Nonzero determinant is fiberwise nondegeneracy. The compatibility
  equation is the change of coordinates for both arguments and for the line-valued output.
* A frame is represented by its invertible matrix in a bundle chart. An embedded principal
  `O(n,ℂ)`-reduction is specified by its fiber subsets in those coordinates, glued by the
  changes of frame coordinates and locally the right `O(n,ℂ)`-orbits of holomorphic frames.
  The local frames witnessing this property are not part of the reduction data.
* "Correspond" means a bijection of the forms and embedded reductions for each fixed
  `X`, `E` and `L`. The source gives no additional naturality condition. The motivating
  argument for scalar-valued forms and the informal request for help are background.
-/

namespace OMA.S_mo_456808

open Set
open scoped Matrix

abbrev Coordinates (N : ℕ) := Fin (N + 1) → ℂ

abbrev Gram (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

abbrev Frame (n : ℕ) := GL (Fin n) ℂ

/-- A presentation by a homogeneous complex projective embedding. -/
structure SmoothProjectiveVariety (N : ℕ) where
  ideal : Ideal (MvPolynomial (Fin (N + 1)) ℂ)
  homogeneous : ∃ equations : Set (MvPolynomial (Fin (N + 1)) ℂ),
    ideal = Ideal.span equations ∧ ∀ p ∈ equations, ∃ d : ℕ, p.IsHomogeneous d
  irreducible : (MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ ideal)).IsPrime
  nonempty : (MvPolynomial.zeroLocus ℂ ideal \ {0}).Nonempty
  smooth : ∀ v ∈ MvPolynomial.zeroLocus ℂ ideal \ {0},
    ∃ (normalCoordinates : Set (Fin (N + 1)))
      (chart : OpenPartialHomeomorph (Coordinates N) (Coordinates N)),
      v ∈ chart.source ∧ DifferentiableOn ℂ chart chart.source ∧
      DifferentiableOn ℂ chart.symm chart.target ∧
      ∀ w ∈ chart.source,
        w ∈ MvPolynomial.zeroLocus ℂ ideal ↔ ∀ i ∈ normalCoordinates, chart w i = 0

/-- Nonzero homogeneous representatives of the projective points. -/
def SmoothProjectiveVariety.representatives {N : ℕ} (X : SmoothProjectiveVariety N) :
    Set (Coordinates N) := MvPolynomial.zeroLocus ℂ X.ideal \ {0}

/-- A relatively open, scale-saturated set of representatives. -/
def IsProjectiveOpen {N : ℕ} (X : SmoothProjectiveVariety N) (U : Set (Coordinates N)) : Prop :=
  (∃ W, IsOpen W ∧ U = X.representatives ∩ W) ∧
  ∀ (x : U) (a : ℂ), a ≠ 0 → a • x.val ∈ U

/-- Local ambient holomorphic extensions express holomorphy on the smooth cone. -/
def HolomorphicOn {N : ℕ} {U : Set (Coordinates N)} (f : U → ℂ) : Prop :=
  ∀ x : U, ∃ (W : Set (Coordinates N)) (g : Coordinates N → ℂ),
    IsOpen W ∧ x.val ∈ W ∧ DifferentiableOn ℂ g W ∧
      ∀ y : U, y.val ∈ W → g y.val = f y

/-- Values agree on any two representatives of the same point in the domain. -/
def ScaleInvariant {N : ℕ} {U : Set (Coordinates N)} {A : Type*} (f : U → A) : Prop :=
  ∀ (x y : U) (a : ℂ), a ≠ 0 → y.val = a • x.val → f y = f x

structure ProjectiveCover {N : ℕ} (X : SmoothProjectiveVariety N) where
  Index : Type
  U : Index → Set (Coordinates N)
  isOpen : ∀ i, IsProjectiveOpen X (U i)
  covers : ∀ x ∈ X.representatives, ∃ i, x ∈ U i

structure HolomorphicBundle {N : ℕ} (X : SmoothProjectiveVariety N) (n : ℕ) where
  cover : ProjectiveCover X
  transition : (j i : cover.Index) → (cover.U j ∩ cover.U i : Set (Coordinates N)) → Frame n
  transition_holomorphic : ∀ j i r c,
    HolomorphicOn fun x => (transition j i x : Gram n) r c
  transition_invariant : ∀ j i, ScaleInvariant (transition j i)
  transition_self : ∀ i x, transition i i x = 1
  cocycle : ∀ (k j i : cover.Index) (x : Coordinates N)
    (hk : x ∈ cover.U k) (hj : x ∈ cover.U j) (hi : x ∈ cover.U i),
      transition k j ⟨x, hk, hj⟩ * transition j i ⟨x, hj, hi⟩ = transition k i ⟨x, hk, hi⟩

structure OrthogonalForms {N n : ℕ} {X : SmoothProjectiveVariety N}
    (E : HolomorphicBundle X n) (L : HolomorphicBundle X 1) where
  gram : (i : E.cover.Index) → (j : L.cover.Index) →
    (E.cover.U i ∩ L.cover.U j : Set (Coordinates N)) → Gram n
  holomorphic : ∀ i j r c, HolomorphicOn fun x => gram i j x r c
  invariant : ∀ i j, ScaleInvariant (gram i j)
  symmetric : ∀ i j x, (gram i j x).IsSymm
  nondegenerate : ∀ i j x, (gram i j x).det ≠ 0
  compatible : ∀ (i i' : E.cover.Index) (j j' : L.cover.Index) (x : Coordinates N)
    (hi : x ∈ E.cover.U i) (hi' : x ∈ E.cover.U i')
    (hj : x ∈ L.cover.U j) (hj' : x ∈ L.cover.U j'),
    (E.transition i' i ⟨x, hi', hi⟩ : Gram n)ᵀ * gram i' j' ⟨x, hi', hj'⟩ *
      (E.transition i' i ⟨x, hi', hi⟩ : Gram n) =
        (L.transition j' j ⟨x, hj', hj⟩ : Gram 1) 0 0 • gram i j ⟨x, hi, hj⟩

structure OrthogonalReductions {N n : ℕ} {X : SmoothProjectiveVariety N}
    (E : HolomorphicBundle X n) where
  frames : (i : E.cover.Index) → E.cover.U i → Set (Frame n)
  invariant : ∀ i, ScaleInvariant (frames i)
  compatible : ∀ (i j : E.cover.Index) (x : Coordinates N)
    (hi : x ∈ E.cover.U i) (hj : x ∈ E.cover.U j) (g : Frame n),
      g ∈ frames i ⟨x, hi⟩ ↔ E.transition j i ⟨x, hj, hi⟩ * g ∈ frames j ⟨x, hj⟩
  localFrame : ∀ (i : E.cover.Index) (x : E.cover.U i),
    ∃ (U : Set (Coordinates N)) (h : U ⊆ E.cover.U i) (s : U → Frame n),
      IsProjectiveOpen X U ∧ x.val ∈ U ∧ ScaleInvariant s ∧
      (∀ r c, HolomorphicOn fun y => (s y : Gram n) r c) ∧
      ∀ (y : U) (g : Frame n), g ∈ frames i ⟨y, h y.property⟩ ↔
        (((s y)⁻¹ * g : Frame n) : Gram n) ∈ Matrix.orthogonalGroup (Fin n) ℂ

/-- Line-valued orthogonal forms correspond to reductions of the original frame bundle. -/
theorem main : ∀ (N : ℕ) (X : SmoothProjectiveVariety N) (n : ℕ)
    (E : HolomorphicBundle X n) (L : HolomorphicBundle X 1),
    Nonempty (OrthogonalForms E L ≃ OrthogonalReductions E) := by
  sorry

end OMA.S_mo_456808
