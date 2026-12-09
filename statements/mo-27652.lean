import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Irreducible

/-!
# Irreducible components of the variety of 2-dimensional subalgebras of M_n(C)

Source: https://mathoverflow.net/questions/27652

For natural numbers `n` and `d`, let `X_{n, d}` denote the variety of `d`-dimensional
associative `ℂ`-subalgebras (not necessarily containing `1`) of `M_n(ℂ)`, viewed as a
Zariski-closed subset of the Grassmannian `Gr(d, M_n(ℂ))` via the Plücker embedding, and let
the unital variant consist of those `d`-dimensional subalgebras containing `1`. The problem
asks to determine the irreducible components of `X_{n, d}` (and its unital counterpart),
specifically requesting the complete answer for `d = 2`.

For `d = 2` and every `n : ℕ`, the irreducible components of `X_{n, 2}` are the Zariski
closures of three pairwise disjoint families of loci:
* `orthIdempLocus n r₁ r₂` (`1 ≤ r₁ ≤ r₂`, `r₁ + r₂ ≤ n`): subalgebras spanned by two
  orthogonal idempotents of ranks `r₁` and `r₂`;
* `leftUnitLocus n r` (`1 ≤ r < n`): noncommutative subalgebras spanned by a rank-`r`
  idempotent `e` and a nonzero `z` with `e * z = z` and `z * e = 0`;
* `rightUnitLocus n r` (`1 ≤ r < n`): noncommutative subalgebras spanned by a rank-`r`
  idempotent `e` and a nonzero `z` with `z * e = z` and `e * z = 0`.
These closures are pairwise distinct, yielding `n ^ 2 / 4 + 2 * (n - 1)` irreducible
components for `n ≥ 1` (and `0` for `n = 0`). For the unital variety at `d = 2`, the
irreducible components are the pairwise distinct Zariski closures of `unitalIdempLocus n r`
for `1 ≤ r` and `2 * r ≤ n`, yielding `n / 2` irreducible components.
-/

namespace OMA.S_mo_27652

/-- The Grassmannian `Gr(d, M_n(ℂ))` of `d`-dimensional `ℂ`-linear subspaces of `M_n(ℂ)`. -/
def Grassmannian (n d : ℕ) : Type :=
  {W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) // Module.finrank ℂ W = d}

/-- Column-index tuples selecting `d` matrix entries for a Plücker `d × d` minor. -/
abbrev PluckerIndex (n d : ℕ) : Type := Fin d → Fin n × Fin n

/-- The Plücker `d × d` minor of a `d`-tuple of `n × n` complex matrices on `I`. -/
noncomputable def pluckerMinor {n d : ℕ}
    (v : Fin d → Matrix (Fin n) (Fin n) ℂ) (I : PluckerIndex n d) : ℂ :=
  Matrix.det (fun i j : Fin d => v i (I j).1 (I j).2)

/-- A set of polynomials in Plücker coordinates is homogeneous if each member is homogeneous
of some degree. -/
def IsHomogeneousSet {n d : ℕ}
    (S : Set (MvPolynomial (PluckerIndex n d) ℂ)) : Prop :=
  ∀ F ∈ S, ∃ m : ℕ, F.IsHomogeneous m

/-- The projective zero locus in `Gr(d, M_n(ℂ))` cut out by a set `S` of homogeneous
polynomials in Plücker coordinates. -/
def pluckerZeroLocus (n d : ℕ)
    (S : Set (MvPolynomial (PluckerIndex n d) ℂ)) : Set (Grassmannian n d) :=
  {W | ∀ F ∈ S, ∀ v : Fin d → Matrix (Fin n) (Fin n) ℂ,
    Submodule.span ℂ (Set.range v) = W.1 →
    MvPolynomial.eval (pluckerMinor v) F = 0}

/-- The Zariski topology on `Gr(d, M_n(ℂ))` induced by the Plücker embedding. -/
instance zariskiTopology (n d : ℕ) : TopologicalSpace (Grassmannian n d) :=
  TopologicalSpace.generateFrom
    {U | ∃ S : Set (MvPolynomial (PluckerIndex n d) ℂ),
      IsHomogeneousSet S ∧ U = (pluckerZeroLocus n d S)ᶜ}

/-- The variety `X_{n, d}` of `d`-dimensional not-necessarily-unital associative
`ℂ`-subalgebras of `M_n(ℂ)`. -/
def subalgebraVariety (n d : ℕ) : Set (Grassmannian n d) :=
  {W | ∀ A ∈ W.1, ∀ B ∈ W.1, A * B ∈ W.1}

/-- The variety of `d`-dimensional unital associative `ℂ`-subalgebras of `M_n(ℂ)`. -/
def unitalSubalgebraVariety (n d : ℕ) : Set (Grassmannian n d) :=
  {W | (∀ A ∈ W.1, ∀ B ∈ W.1, A * B ∈ W.1) ∧ (1 : Matrix (Fin n) (Fin n) ℂ) ∈ W.1}

/-- Locus in `X_{n, 2}` of subalgebras spanned by two orthogonal idempotents of ranks `r₁`
and `r₂`. -/
def orthIdempLocus (n r₁ r₂ : ℕ) : Set (subalgebraVariety n 2) :=
  {W | ∃ e₁ e₂ : Matrix (Fin n) (Fin n) ℂ,
    e₁ * e₁ = e₁ ∧ e₂ * e₂ = e₂ ∧ e₁ * e₂ = 0 ∧ e₂ * e₁ = 0 ∧
    e₁.rank = r₁ ∧ e₂.rank = r₂ ∧
    W.1.1 = Submodule.span ℂ {e₁, e₂}}

/-- Locus in `X_{n, 2}` of subalgebras spanned by a rank-`r` idempotent `e` and a nonzero `z`
with `e * z = z` and `z * e = 0`. -/
def leftUnitLocus (n r : ℕ) : Set (subalgebraVariety n 2) :=
  {W | ∃ e z : Matrix (Fin n) (Fin n) ℂ,
    e * e = e ∧ e * z = z ∧ z * e = 0 ∧ z ≠ 0 ∧
    e.rank = r ∧
    W.1.1 = Submodule.span ℂ {e, z}}

/-- Locus in `X_{n, 2}` of subalgebras spanned by a rank-`r` idempotent `e` and a nonzero `z`
with `z * e = z` and `e * z = 0`. -/
def rightUnitLocus (n r : ℕ) : Set (subalgebraVariety n 2) :=
  {W | ∃ e z : Matrix (Fin n) (Fin n) ℂ,
    e * e = e ∧ z * e = z ∧ e * z = 0 ∧ z ≠ 0 ∧
    e.rank = r ∧
    W.1.1 = Submodule.span ℂ {e, z}}

/-- Parameter type for the irreducible components of `X_{n, 2}`. -/
inductive ComponentIndex (n : ℕ) : Type
  | orthIdemp (r₁ r₂ : ℕ) (h₁ : 1 ≤ r₁) (h₁₂ : r₁ ≤ r₂) (hsum : r₁ + r₂ ≤ n)
  | leftUnit (r : ℕ) (h₁ : 1 ≤ r) (hr : r < n)
  | rightUnit (r : ℕ) (h₁ : 1 ≤ r) (hr : r < n)

/-- The Zariski closure in `X_{n, 2}` of the locus attached to a `ComponentIndex n`. -/
def componentClosure (n : ℕ) : ComponentIndex n → Set (subalgebraVariety n 2)
  | .orthIdemp r₁ r₂ _ _ _ => closure (orthIdempLocus n r₁ r₂)
  | .leftUnit r _ _ => closure (leftUnitLocus n r)
  | .rightUnit r _ _ => closure (rightUnitLocus n r)

/-- Locus in the unital variety at `d = 2` of subalgebras spanned by complementary orthogonal
idempotents of ranks `r` and `n - r`. -/
def unitalIdempLocus (n r : ℕ) : Set (unitalSubalgebraVariety n 2) :=
  {W | ∃ e₁ e₂ : Matrix (Fin n) (Fin n) ℂ,
    e₁ * e₁ = e₁ ∧ e₂ * e₂ = e₂ ∧ e₁ * e₂ = 0 ∧ e₂ * e₁ = 0 ∧ e₁ + e₂ = 1 ∧
    e₁.rank = r ∧ e₂.rank = n - r ∧
    W.1.1 = Submodule.span ℂ {e₁, e₂}}

/-- Parameter type for the irreducible components of the unital variety at `d = 2`. -/
def UnitalComponentIndex (n : ℕ) : Type :=
  {r : ℕ // 1 ≤ r ∧ 2 * r ≤ n}

/-- The Zariski closure in the unital variety at `d = 2` of `unitalIdempLocus n r`. -/
def unitalComponentClosure (n : ℕ) (idx : UnitalComponentIndex n) :
    Set (unitalSubalgebraVariety n 2) :=
  closure (unitalIdempLocus n idx.1)

/-- Complete classification of the irreducible components of the variety `X_{n, 2}` of
`2`-dimensional associative `ℂ`-subalgebras of `M_n(ℂ)` (both not-necessarily-unital and
unital) for every `n : ℕ`. -/
theorem main : ∀ n : ℕ,
    IsClosed (subalgebraVariety n 2) ∧
    irreducibleComponents (subalgebraVariety n 2) = Set.range (componentClosure n) ∧
    Function.Injective (componentClosure n) ∧
    (irreducibleComponents (subalgebraVariety n 2)).ncard =
      (if n = 0 then 0 else n ^ 2 / 4 + 2 * (n - 1)) ∧
    IsClosed (unitalSubalgebraVariety n 2) ∧
    irreducibleComponents (unitalSubalgebraVariety n 2) =
      Set.range (unitalComponentClosure n) ∧
    Function.Injective (unitalComponentClosure n) ∧
    (irreducibleComponents (unitalSubalgebraVariety n 2)).ncard = n / 2 := by
  sorry

end OMA.S_mo_27652
