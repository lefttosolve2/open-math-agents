import Mathlib

/-!
# Canonical forms for representations of tame algebras

Source: https://mathoverflow.net/questions/292268

Does tameness of a finite-dimensional associative unital algebra `A` over an algebraically
closed field `k` have a characterization by requiring every finite-dimensional indecomposable
representation of `A` to be writable, after a choice of basis, with entries in `{0, 1, λ}` for
some `λ : k`, or under the relaxed condition with entries in `F(λ)` where `F` is the prime
subfield of `k`?
-/

namespace OMA.S_mo_292268

/-- Two `d`-dimensional matrix representations of a `k`-algebra `A` are isomorphic if they
are conjugate by an invertible `d × d` matrix over `k`. -/
def IsRepIso (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A] (d : ℕ)
    (ρ₁ ρ₂ : A →ₐ[k] Matrix (Fin d) (Fin d) k) : Prop :=
  ∃ P : (Matrix (Fin d) (Fin d) k)ˣ,
    ∀ a : A,
      (P : Matrix (Fin d) (Fin d) k) * ρ₁ a *
        ((P⁻¹ : (Matrix (Fin d) (Fin d) k)ˣ) : Matrix (Fin d) (Fin d) k) = ρ₂ a

/-- A `d`-dimensional representation `ρ` of a `k`-algebra `A` is indecomposable if `d > 0`
and every `A`-equivariant idempotent matrix is `0` or `1`. -/
def IsIndecomposableRep (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A] (d : ℕ)
    (ρ : A →ₐ[k] Matrix (Fin d) (Fin d) k) : Prop :=
  0 < d ∧ ∀ E : Matrix (Fin d) (Fin d) k,
    E * E = E → (∀ a : A, E * ρ a = ρ a * E) → E = 0 ∨ E = 1

/-- Specialization of a `1`-parameter polynomial family `Φ : A →ₐ[k] M_d(k[X])`
(i.e. an `(A, k[X])`-bimodule free of rank `d` over `k[X]`) at `t : k`. -/
noncomputable def evalPolyRep (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A] (d : ℕ)
    (Φ : A →ₐ[k] Matrix (Fin d) (Fin d) (Polynomial k)) (t : k) :
    A →ₐ[k] Matrix (Fin d) (Fin d) k :=
  (AlgHom.mapMatrix (Polynomial.aeval t)).comp Φ

/-- Drozd's definition of a tame finite-dimensional `k`-algebra: for every dimension `d > 0`,
all but finitely many isomorphism classes of `d`-dimensional indecomposable `A`-modules arise
as specializations of finitely many `(A, k[X])`-bimodules free of rank `d` over `k[X]`. -/
def IsTame (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A] : Prop :=
  ∀ d : ℕ, 0 < d →
    ∃ (n : ℕ) (Φ : Fin n → (A →ₐ[k] Matrix (Fin d) (Fin d) (Polynomial k)))
      (m : ℕ) (E : Fin m → (A →ₐ[k] Matrix (Fin d) (Fin d) k)),
      ∀ ρ : A →ₐ[k] Matrix (Fin d) (Fin d) k, IsIndecomposableRep k A d ρ →
        (∃ j : Fin m, IsRepIso k A d ρ (E j)) ∨
        (∃ (i : Fin n) (t : k), IsRepIso k A d ρ (evalPolyRep k A d (Φ i) t))

/-- An admissible bound quiver presentation `A ≅ kQ / I` (`J^m ⊆ I ⊆ J^2`) of a
finite-dimensional `k`-algebra `A`, given by a finite quiver `(V, Arr, src, dst)`,
nonzero orthogonal vertex idempotents `e : V → A` summing to `1`, and arrow elements
`arr : Arr → A` generating a nilpotent two-sided ideal `J` (so `J^m = 0`) that are
`k`-linearly independent modulo `J^2` (so `I ⊆ J^2`). -/
structure AdmissibleBoundQuiver (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A] where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  Arr : Type
  [fintypeArr : Fintype Arr]
  [decEqArr : DecidableEq Arr]
  src : Arr → V
  dst : Arr → V
  e : V → A
  arr : Arr → A
  e_ne_zero : ∀ v, e v ≠ 0
  e_mul : ∀ u v, e u * e v = if u = v then e u else 0
  e_sum : ∑ v : V, e v = 1
  arr_compat : ∀ a, e (dst a) * arr a * e (src a) = arr a
  generates : Algebra.adjoin k (Set.range e ∪ Set.range arr) = ⊤
  rad : Submodule k A
  rad_mem_arr : ∀ a, arr a ∈ rad
  rad_mul_left : ∀ x y, y ∈ rad → x * y ∈ rad
  rad_mul_right : ∀ x y, x ∈ rad → x * y ∈ rad
  rad_nilpotent : ∃ m : ℕ, 2 ≤ m ∧ ∀ f : Fin m → A, (∀ i, f i ∈ rad) → (List.ofFn f).prod = 0
  arr_indep_mod_radSq :
    ∀ c : Arr → k,
      (∃ (n : ℕ) (x y : Fin n → A),
        (∀ i, x i ∈ rad) ∧ (∀ i, y i ∈ rad) ∧
        (∑ a : Arr, c a • arr a) = ∑ i : Fin n, x i * y i) →
      ∀ a, c a = 0

/-- Every finite-dimensional indecomposable representation of the bound quiver `(Q, I)` can be
written, in some basis, with all arrow matrices having entries in `{0, 1, λ}` for some `λ : k`. -/
def AllIndecOver01Lambda (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A]
    (Q : AdmissibleBoundQuiver k A) : Prop :=
  ∀ (d : ℕ) (ρ : A →ₐ[k] Matrix (Fin d) (Fin d) k), IsIndecomposableRep k A d ρ →
    ∃ (P : (Matrix (Fin d) (Fin d) k)ˣ) (lam : k),
      ∀ (a : Q.Arr) (r c : Fin d),
        ((P : Matrix (Fin d) (Fin d) k) * ρ (Q.arr a) *
          ((P⁻¹ : (Matrix (Fin d) (Fin d) k)ˣ) : Matrix (Fin d) (Fin d) k)) r c ∈
          ({0, 1, lam} : Set k)

/-- Every finite-dimensional indecomposable representation of the bound quiver `(Q, I)` can be
written, in some basis, with all arrow matrices having entries in `F(λ)` (`Subfield.closure {λ}`),
where `F` is the prime subfield of `k`. -/
def AllIndecOverPrimeFieldLambda (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A]
    (Q : AdmissibleBoundQuiver k A) : Prop :=
  ∀ (d : ℕ) (ρ : A →ₐ[k] Matrix (Fin d) (Fin d) k), IsIndecomposableRep k A d ρ →
    ∃ (P : (Matrix (Fin d) (Fin d) k)ˣ) (lam : k),
      ∀ (a : Q.Arr) (r c : Fin d),
        ((P : Matrix (Fin d) (Fin d) k) * ρ (Q.arr a) *
          ((P⁻¹ : (Matrix (Fin d) (Fin d) k)ˣ) : Matrix (Fin d) (Fin d) k)) r c ∈
          (Subfield.closure ({lam} : Set k) : Set k)

/-- Presentation-independent relaxed `F(λ)` property: there exists some finite generating set
of `A` as a `k`-algebra in which every finite-dimensional indecomposable representation can be
conjugated to have all generator matrices defined over `F(λ)` for some `λ : k`. -/
def HasIntrinsicPrimeFieldForm (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A] : Prop :=
  ∃ (m : ℕ) (gens : Fin m → A),
    Algebra.adjoin k (Set.range gens) = ⊤ ∧
    ∀ (d : ℕ) (ρ : A →ₐ[k] Matrix (Fin d) (Fin d) k), IsIndecomposableRep k A d ρ →
      ∃ (P : (Matrix (Fin d) (Fin d) k)ˣ) (lam : k),
        ∀ (i : Fin m) (r c : Fin d),
          ((P : Matrix (Fin d) (Fin d) k) * ρ (gens i) *
            ((P⁻¹ : (Matrix (Fin d) (Fin d) k)ˣ) : Matrix (Fin d) (Fin d) k)) r c ∈
            (Subfield.closure ({lam} : Set k) : Set k)

/-- MathOverflow 292268: can tame algebras over an algebraically closed field `k` be
characterized by requiring every finite-dimensional indecomposable representation to be
writable (after a choice of basis) with entries in `{0, 1, λ}` (for admissible bound quiver
algebras), or under the relaxed condition with entries in `F(λ)` (either for admissible bound
quiver presentations or presentation-independently)? -/
theorem main :
    (∀ (k : Type) [Field k] [IsAlgClosed k]
      (A : Type) [Ring A] [Algebra k A] [Module.Finite k A]
      (Q : AdmissibleBoundQuiver k A),
        IsTame k A ↔ AllIndecOver01Lambda k A Q) ∨
    (∀ (k : Type) [Field k] [IsAlgClosed k]
      (A : Type) [Ring A] [Algebra k A] [Module.Finite k A]
      (Q : AdmissibleBoundQuiver k A),
        IsTame k A ↔ AllIndecOverPrimeFieldLambda k A Q) ∨
    (∀ (k : Type) [Field k] [IsAlgClosed k]
      (A : Type) [Ring A] [Algebra k A] [Module.Finite k A],
        IsTame k A ↔ HasIntrinsicPrimeFieldForm k A) := by
  sorry

end OMA.S_mo_292268
