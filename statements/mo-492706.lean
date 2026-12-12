import Mathlib

/-!
# Two bounded matrix criteria for s-purity and s-flatness

Source: https://mathoverflow.net/questions/492706
Credit: @czm111111

The ring may be noncommutative. Identify a short exact sequence with a submodule
A of B and the quotient map, up to isomorphism. We use the usual equivalent
tests for the two tensor conditions.

* Every simple right module is R/I for some maximal right ideal I. Tensoring it
  with B gives B/IB as an additive group. Thus s-purity says A ∩ IB ⊆ IA.
  The products are additive sums with coefficients from I on the left.
* Purity is the finite equations criterion. A solution in B for a finite list of
  rows with constants in A can be replaced by a solution in A. A linear map from
  the free left module assigns values to the unknowns. Only finitely many of the
  variables occur in the finitely many rows.
* Flatness means that every short exact sequence ending in the module is pure.
  Replace pure by s-pure to get the question's s-flatness.

Both answers below use only submodules of row vectors over R, with at most
max(aleph-zero, cardinality of R) columns. In particular **countably many
columns suffice for every countable ring**, regardless of how many maximal
right ideals it has. An endomorphism is a row-finite matrix acting on the right.

For background on s-purity and max-flatness see
https://doi.org/10.1007/s00200-020-00482-4.
-/

namespace OMA.S_mo_492706

open Cardinal

universe u

variable {R : Type u} [Ring R] {B : Type u} [AddCommGroup B] [Module R B]

/-- A finite sum with the indicated ordered list of left coefficients. -/
def Word (A : Submodule R B) : List R → B → Prop
  | [], x => x = 0
  | r :: c, x => ∃ a ∈ A, Word A c (x - r • a)

/-- Membership in IA. In general this is an additive subgroup, not a left submodule. -/
def InProd (I : Ideal Rᵐᵒᵖ) (A : Submodule R B) (x : B) : Prop :=
  ∃ c : List R, (∀ r ∈ c, MulOpposite.op r ∈ I) ∧ Word A c x

def SimplePure (A : Submodule R B) : Prop :=
  ∀ I : Ideal Rᵐᵒᵖ, I.IsMaximal → ∀ x ∈ A, InProd I ⊤ x → InProd I A x

def EqPure (A : Submodule R B) : Prop :=
  ∀ (J : Type u) (s : Set (J →₀ R)), s.Finite →
    ∀ f : (J →₀ R) →ₗ[R] B, (∀ x ∈ s, f x ∈ A) →
      ∃ g : (J →₀ R) →ₗ[R] B, (∀ x, g x ∈ A) ∧ ∀ x ∈ s, g x = f x

variable (R) in
def QuestionOne : Prop :=
  ∀ (X : Type u) [AddCommGroup X] [Module R X] (A : Submodule R X),
    SimplePure A → EqPure A

def SimpleFlat (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ (X : Type u) [AddCommGroup X] [Module R X] (p : X →ₗ[R] M),
    Function.Surjective p → SimplePure (LinearMap.ker p)

def Flat (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ (X : Type u) [AddCommGroup X] [Module R X] (p : X →ₗ[R] M),
    Function.Surjective p → EqPure (LinearMap.ker p)

variable (R) in
def QuestionTwo : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M], SimpleFlat R M → Flat R M

variable {D : Type u}

/-- K ∩ IF ⊆ IK + L for every maximal right ideal, where F is the row space. -/
def IdealTest (K L : Submodule R (D →₀ R)) : Prop :=
  ∀ I : Ideal Rᵐᵒᵖ, I.IsMaximal → ∀ x ∈ K, InProd I ⊤ x →
    ∃ y, InProd I K y ∧ x - y ∈ L

/-- A single matrix with rows in K fixes the specified rows modulo L. -/
def Interpolate (K L : Submodule R (D →₀ R)) (s : Set (D →₀ R)) : Prop :=
  ∃ h : (D →₀ R) →ₗ[R] (D →₀ R), (∀ x, h x ∈ K) ∧ ∀ x ∈ s, x - h x ∈ L

theorem main :
    ∀ (R : Type u) [Ring R],
      (QuestionOne R ↔
        ∀ (D : Type u), #D ≤ max #R ℵ₀ →
          ∀ K L : Submodule R (D →₀ R), L ≤ K → IdealTest K L →
            ∀ s : Set (D →₀ R), s.Finite → s ⊆ K → Interpolate K L s) ∧
      (QuestionTwo R ↔
        ∀ (D : Type u), #D ≤ max #R ℵ₀ →
          ∀ K : Submodule R (D →₀ R), IdealTest K ⊥ →
            ∀ x ∈ K, Interpolate K ⊥ {x}) := by
  sorry

end OMA.S_mo_492706
