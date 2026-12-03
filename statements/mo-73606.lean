import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Lattices in Hermitian spaces over local fields

Source: https://mathoverflow.net/questions/73606

A $p$-adic field is represented as a finite extension of `ℚ_[p]`. In both fields
the ring of integers is the integral closure of `ℤ_[p]`. The standard lattice
consists of the vectors with integral coordinates. A lattice is a finitely
generated module over the ring of integers which spans the entire vector space.
Integrality tests the value of the form on each vector paired with itself.

The group is described by preservation of the diagonal values of the Hermitian
form. Polarization recovers the form from these values over the quadratic
extension in characteristic zero. Both questions are stated for every quadratic
extension, every positive dimension and every maximal integral over-lattice.

The two stabilizers $K$ and $K'$ are compact open in the unitary group.
Their Haar volumes agree exactly when their indices over $K\cap K'$ agree,
by the coset decompositions and positivity and finiteness of the measure of
the intersection. The two orbit cardinalities below are these indices by
orbit–stabilizer.
-/

namespace OMA.S_mo_73606

open scoped Pointwise
noncomputable section

variable {R E V : Type*} [CommRing R] [Field E] [Algebra R E]
  [AddCommGroup V] [Module E V]

/-- The subgroup of linear automorphisms preserving the diagonal values. -/
def unitary (q : V → E) : Subgroup (V ≃ₗ[E] V) where
  carrier := {g | ∀ x, q (g x) = q x}
  one_mem' := fun _ => rfl
  mul_mem' hg hh := fun x => (hg _).trans (hh x)
  inv_mem' {g} hg := fun x => by simpa using (hg (g.symm x)).symm

/-- The stabilizer inside the unitary group, viewed in the ambient linear group. -/
def latticeStabilizer (q : V → E) (L : Set V) : Subgroup (V ≃ₗ[E] V) :=
  unitary q ⊓ MulAction.stabilizer (V ≃ₗ[E] V) L

/-- Haar-volume comparison via the two indices over the common stabilizer. -/
def sameVolume (q : V → E) (L M : Set V) : Prop :=
  Cardinal.mk (MulAction.orbit (latticeStabilizer q L) M) =
    Cardinal.mk (MulAction.orbit (latticeStabilizer q M) L)

/-- A full lattice over the ring of integers of the larger field. -/
def isLattice (L : Submodule (integralClosure R E) V) : Prop :=
  L.FG ∧ Submodule.span E (L : Set V) = ⊤

/-- The lattice spanned by the coordinate vectors over the ring of integers. -/
def standardLattice (R E : Type*) [CommRing R] [Field E] [Algebra R E] (n : ℕ) :
    Submodule (integralClosure R E) (Fin n → E) where
  carrier := {x | ∀ i, IsIntegral R (x i)}
  zero_mem' := fun _ => isIntegral_zero
  add_mem' hx hy := fun i => (hx i).add (hy i)
  smul_mem' c _ hx := fun i => c.property.mul (hx i)

/-- The diagonal values of the specified Hermitian form. -/
def diagonalNorm {F : Type*} [Field F] [Algebra F E] (σ : E ≃ₐ[F] E) {n : ℕ}
    (x : Fin n → E) : E :=
  ∑ i, x i * σ (x i)

/-- The norm of every lattice vector belongs to the ring of integers of the base field. -/
def normIntegral {F : Type*} [Field F] [Algebra R F] [Algebra F E]
    (q : V → E) (L : Submodule (integralClosure R E) V) : Prop :=
  ∀ x ∈ L, ∃ a : integralClosure R F, algebraMap F E (a : F) = q x

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (F E : Type) [Field F] [Field E]
      [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] [Algebra F E]
      [Algebra ℤ_[p] F] [Algebra ℤ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] F]
      [IsScalarTower ℤ_[p] F E],
      Module.finrank F E = 2 →
      ∀ (σ : E ≃ₐ[F] E), σ ≠ AlgEquiv.refl →
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (M : Submodule (integralClosure ℤ_[p] E) (Fin n → E)),
        let L := standardLattice ℤ_[p] E n
        let q := diagonalNorm σ (n := n)
        L ≤ M → isLattice M → normIntegral (R := ℤ_[p]) (F := F) q M →
        (∀ N : Submodule (integralClosure ℤ_[p] E) (Fin n → E),
          M ≤ N → isLattice N → normIntegral (R := ℤ_[p]) (F := F) q N → N = M) →
        latticeStabilizer q (L : Set (Fin n → E)) = latticeStabilizer q (M : Set (Fin n → E)) ∧
        (latticeStabilizer q (L : Set (Fin n → E)) ≠ latticeStabilizer q (M : Set (Fin n → E)) →
          sameVolume q (L : Set (Fin n → E)) (M : Set (Fin n → E))) := by sorry

end
end OMA.S_mo_73606
