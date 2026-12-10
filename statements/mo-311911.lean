import Mathlib

/-!
# Can we abelianize quasi-isomorphisms of dga?

Source: https://mathoverflow.net/questions/311911
Credit: @nlhoahiep

Question, as the source states it: "Suppose that A ← X₁ → ... ← Xₘ → B is quiso of differential
graded algebras, and A, B happen to be (graded) commutative. Can we find commutative Y₁, ..., Yₙ
connecting A and B?"

Conventions (standard readings, none stated otherwise in the source):
* Differential graded algebras (DGAs) are taken over an arbitrary base field `k` (`[Field k]`);
  the source does not restrict the characteristic.
* A DGA (`DGA k`) is a unital associative `k`-algebra internally `ℤ`-graded by `k`-submodules via
  Mathlib's `GradedAlgebra` (`SetLike.GradedMonoid` and `DirectSum.Decomposition`), equipped with
  a `k`-linear differential `d` of cohomological degree `+1` (`d (grade n) ⊆ grade (n + 1)`)
  satisfying `d ∘ d = 0` and the graded Leibniz rule
  `d (x * y) = d x * y + (-1 : k) ^ n • (x * d y)` for `x ∈ grade n`.
  (Homological grading of degree `-1` is equivalent via negating degrees.)
* "(Graded) commutative" (`DGA.IsGradedComm`) means strictly graded-commutative:
  `x * y = (-1 : k) ^ (i * j) • (y * x)` for homogeneous `x ∈ grade i` and `y ∈ grade j`, and
  `x * x = 0` for homogeneous `x` of odd degree (automatic when `char k ≠ 2`, and standard for
  CDGAs in characteristic `2`).
* A DGA homomorphism (`DGAHom`) is a unital `k`-algebra homomorphism (`→ₐ[k]`) preserving the
  grading and commuting with `d`. It is a quasi-isomorphism (`IsQuasiIso`) if it induces a
  bijection on cohomology `H^n(A) → H^n(B)` for every `n : ℤ`, expressed directly as injectivity
  and surjectivity on degree-`n` cocycles modulo degree-`n` coboundaries.
* Finite zig-zags of quasi-isomorphisms are encoded by the equivalence closure `Relation.EqvGen`
  of the existence of a quasi-isomorphism (`DGAQuasiIso` on `DGA k`, and `CDGAQuasiIso` on the
  full subtype `{X : DGA k // X.IsGradedComm}` of graded-commutative DGAs). Inserting identity
  quasi-isomorphisms shows this is equivalent to an alternating zig-zag
  `A ← X₁ → … ← Xₘ → B` (and likewise with commutative `Y₁, …, Yₙ`).
* All ground fields and DGA carriers live in the fixed universe `Type`.

`main` states the positive answer.
-/

namespace OMA.S_mo_311911

/-- A (cohomologically `ℤ`-graded, unital, associative) differential graded algebra over a
field `k`. -/
structure DGA (k : Type) [Field k] where
  carrier : Type
  [ring : Ring carrier]
  [algebra : Algebra k carrier]
  grade : ℤ → Submodule k carrier
  [gradedAlgebra : GradedAlgebra grade]
  d : carrier →ₗ[k] carrier
  d_mem : ∀ n : ℤ, ∀ x ∈ grade n, d x ∈ grade (n + 1)
  d_comp_d : ∀ x : carrier, d (d x) = 0
  leibniz : ∀ n : ℤ, ∀ x ∈ grade n, ∀ y : carrier,
    d (x * y) = d x * y + (-1 : k) ^ n • (x * d y)

instance {k : Type} [Field k] (A : DGA k) : Ring A.carrier := A.ring
instance {k : Type} [Field k] (A : DGA k) : Algebra k A.carrier := A.algebra
instance {k : Type} [Field k] (A : DGA k) : GradedAlgebra A.grade := A.gradedAlgebra

/-- A DGA is (strictly) graded-commutative if `x * y = (-1)^(i * j) • (y * x)` for homogeneous
elements `x` of degree `i` and `y` of degree `j`, and `x * x = 0` for homogeneous elements of
odd degree. -/
def DGA.IsGradedComm {k : Type} [Field k] (A : DGA k) : Prop :=
  (∀ i j : ℤ, ∀ x ∈ A.grade i, ∀ y ∈ A.grade j,
    x * y = (-1 : k) ^ (i * j) • (y * x)) ∧
  (∀ i : ℤ, Odd i → ∀ x ∈ A.grade i, x * x = 0)

/-- A homomorphism of differential graded algebras over `k`: a `k`-algebra homomorphism that
preserves the grading and commutes with the differential. -/
structure DGAHom {k : Type} [Field k] (A B : DGA k) where
  toAlgHom : A.carrier →ₐ[k] B.carrier
  map_grade : ∀ n : ℤ, ∀ x ∈ A.grade n, toAlgHom x ∈ B.grade n
  map_d : ∀ x : A.carrier, toAlgHom (A.d x) = B.d (toAlgHom x)

/-- A DGA homomorphism `f : A → B` is a quasi-isomorphism if it induces a bijection on
cohomology `H^n(A) → H^n(B)` in every degree `n : ℤ`. -/
def IsQuasiIso {k : Type} [Field k] {A B : DGA k} (f : DGAHom A B) : Prop :=
  ∀ n : ℤ,
    (∀ x ∈ A.grade n, A.d x = 0 →
      (∃ y ∈ B.grade (n - 1), B.d y = f.toAlgHom x) →
      ∃ z ∈ A.grade (n - 1), A.d z = x) ∧
    (∀ b ∈ B.grade n, B.d b = 0 →
      ∃ a ∈ A.grade n, A.d a = 0 ∧ ∃ y ∈ B.grade (n - 1), b = f.toAlgHom a + B.d y)

/-- Two DGAs are quasi-isomorphic if they are connected by a finite zig-zag of DGA
quasi-isomorphisms. -/
def DGAQuasiIso {k : Type} [Field k] : DGA k → DGA k → Prop :=
  Relation.EqvGen fun X Y => ∃ f : DGAHom X Y, IsQuasiIso f

/-- Two graded-commutative DGAs are quasi-isomorphic as CDGAs if they are connected by a finite
zig-zag of quasi-isomorphisms through graded-commutative DGAs. -/
def CDGAQuasiIso {k : Type} [Field k] (A B : DGA k)
    (hA : A.IsGradedComm) (hB : B.IsGradedComm) : Prop :=
  Relation.EqvGen
    (fun X Y : {X : DGA k // X.IsGradedComm} => ∃ f : DGAHom X.1 Y.1, IsQuasiIso f)
    ⟨A, hA⟩ ⟨B, hB⟩

theorem main :
    ∀ (k : Type) [Field k] (A B : DGA k) (hA : A.IsGradedComm) (hB : B.IsGradedComm),
      DGAQuasiIso A B → CDGAQuasiIso A B hA hB := by
  sorry

end OMA.S_mo_311911
