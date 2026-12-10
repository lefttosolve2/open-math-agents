import Mathlib

/-!
# Are the relations of being homeomorphic or being homotopy equivalent on the compact polyhedra definable in the structure of the natural numbers?

Source: https://mathoverflow.net/questions/446032
Credit: @nlhoahiep

Question, as the source states it: "Let $K(\mathbb{N})$ denote the set of all finite simplicial
complexes with vertices in $\mathbb{N}$. Let $f\colon \mathbb{N} \to K(\mathbb{N})$ be a computable
bijection. Let $R = \{ (m, n) \mid m, n$ are natural numbers and the polyhedra $|f(m)|$ and
$|f(n)|$ are homeomorphic $\}$ and $S = \{ (m, n) \mid m, n$ are natural numbers and the polyhedra
$|f(m)|$ and $|f(n)|$ are homotopy equivalent $\}$. Are the relations $R$ and $S$ definable in the
structure $\mathbb{N}$?"

Conventions (standard readings, none stated otherwise in the source):
* A finite simplicial complex with vertices in `ℕ` (`FiniteSimplicialComplex`) is a finite set
  `faces : Finset (Finset ℕ)` of nonempty finite subsets of `ℕ` closed under taking nonempty
  subsets (matching Mathlib's `PreAbstractSimplicialComplex` / `Geometry.SimplicialComplex`
  convention excluding the empty face; the empty complex `faces = ∅` is included and has empty
  polyhedron, which does not affect definability).
* The polyhedron `|K|` (`polyhedron K`) is the geometric realization of `K` as the union of the
  closed standard simplices spanned by the faces of `K` inside `ℕ → ℝ` with the subspace topology
  inherited from the product topology. Since `K` has finitely many vertices, this topology coincides
  with the Euclidean topology on the finite-dimensional space spanned by the vertices of `K`.
* Homeomorphism and homotopy equivalence of polyhedra are Mathlib's `Homeomorph` (`≃ₜ`) and
  `ContinuousMap.HomotopyEquiv` on the subtype `↥(polyhedron K)`.
* Computability of a bijection `f : ℕ → FiniteSimplicialComplex` is expressed via Mathlib's
  `Computable (fun n => (f n).faces)` using Mathlib's canonical primitive-recursive `Denumerable` /
  `Primcodable` encoding of `Finset (Finset ℕ)`. Since `f` is a bijection on a `Primcodable` type
  with decidable equality, its inverse is automatically computable, and any two computable
  bijections differ by a computable (hence arithmetically definable) permutation of `ℕ`.
* "The structure `ℕ`" is the standard first-order structure of arithmetic `(ℕ; 0, 1, +, *)`
  (`arithLanguage` with `natArithStructure`). Definability of binary relations on `ℕ` is Mathlib's
  `Set.Definable₂` over `∅` (which is equivalent to definability with arbitrary parameters from `ℕ`,
  and to definability in `(ℕ; +, *)` or `(ℕ; 0, 1, +, *, <)`).

`main` states the positive answer (that both `R` and `S` are definable in `ℕ`).
-/

namespace OMA.S_mo_446032

/-- A finite abstract simplicial complex with vertices in `ℕ`: a finite collection of nonempty
finite subsets of `ℕ` closed under taking nonempty subsets. -/
structure FiniteSimplicialComplex where
  faces : Finset (Finset ℕ)
  nonempty_of_mem : ∀ s ∈ faces, s.Nonempty
  down_closed : ∀ s ∈ faces, ∀ t ⊆ s, t.Nonempty → t ∈ faces

/-- The geometric realization (compact polyhedron) `|K|` of a finite simplicial complex `K`,
realized inside `ℕ → ℝ` with the subspace topology from the product topology. -/
def polyhedron (K : FiniteSimplicialComplex) : Set (ℕ → ℝ) :=
  { x : ℕ → ℝ |
    (∀ v, 0 ≤ x v) ∧
    ∃ s ∈ K.faces, (∀ v, x v ≠ 0 → v ∈ s) ∧ ∑ v ∈ s, x v = 1 }

/-- The function symbols `{0, 1, +, *}` of the first-order language of arithmetic. -/
inductive ArithFunc : ℕ → Type
  | zero : ArithFunc 0
  | one : ArithFunc 0
  | add : ArithFunc 2
  | mul : ArithFunc 2

/-- The first-order language of arithmetic with function symbols `{0, 1, +, *}`. -/
def arithLanguage : FirstOrder.Language :=
  { Functions := ArithFunc
    Relations := fun _ => Empty }

/-- The standard structure `(ℕ; 0, 1, +, *)` for `arithLanguage`. -/
instance natArithStructure : arithLanguage.Structure ℕ where
  funMap := fun {n} f =>
    match n, f with
    | _, .zero => fun _ => 0
    | _, .one => fun _ => 1
    | _, .add => fun v => v 0 + v 1
    | _, .mul => fun v => v 0 * v 1
  RelMap := fun {_} r => Empty.elim r

theorem main :
    ∀ (f : ℕ → FiniteSimplicialComplex),
      Function.Bijective f →
      Computable (fun n => (f n).faces) →
      let R : Set (ℕ × ℕ) :=
        { p | Nonempty (polyhedron (f p.1) ≃ₜ polyhedron (f p.2)) }
      let S : Set (ℕ × ℕ) :=
        { p | Nonempty (ContinuousMap.HomotopyEquiv (polyhedron (f p.1)) (polyhedron (f p.2))) }
      (∅ : Set ℕ).Definable₂ arithLanguage R ∧ (∅ : Set ℕ).Definable₂ arithLanguage S := by
  sorry

end OMA.S_mo_446032
