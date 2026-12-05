import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Invariants
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Restriction of representations from SO(2n) to SO(2n - 1) and K-fixed vectors

Source: https://mathoverflow.net/questions/109620

Let F be a p-adic field, G the split SO(2n) over F, and H the split SO(2n - 1)
in G. Let π be an irreducible admissible representation of G whose restriction
to H is irreducible and admissible, and let K be a compact open subgroup of G.
The source asks:

> Does π′^(K∩H) ≠ 0 imply π^K ≠ 0?

We use the antidiagonal split form on 2n coordinates. The subgroup H is the
stabilizer of a nonisotropic vector v, acting on its orthogonal complement.
That complement is a split odd-dimensional quadratic space. The parameter
rank + 1 is n.
-/

namespace OMA.S_mo_109620

open Matrix

abbrev Index (rank : ℕ) := Fin (rank + rank + 2)

def splitForm (F : Type*) [Field F] (rank : ℕ) : Matrix (Index rank) (Index rank) F :=
  fun i j => if i = j.rev then 1 else 0

def specialOrthogonal (F : Type*) [Field F] (rank : ℕ) :
    Subgroup (Matrix.SpecialLinearGroup (Index rank) F) where
  carrier := {g | g.1ᵀ * splitForm F rank * g.1 =
    splitForm F rank}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change x.1ᵀ * splitForm F rank * x.1 = splitForm F rank at hx
    change y.1ᵀ * splitForm F rank * y.1 = splitForm F rank at hy
    change ((x * y).1ᵀ * splitForm F rank * (x * y).1 = splitForm F rank)
    simp only [SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
    calc
      _ = y.1ᵀ * (x.1ᵀ * splitForm F rank * x.1) * y.1 := by
        simp only [mul_assoc]
      _ = _ := by rw [hx, hy]
  inv_mem' := by
    intro x hx
    change x.1ᵀ * splitForm F rank * x.1 = splitForm F rank at hx
    change (x⁻¹).1ᵀ * splitForm F rank * (x⁻¹).1 = splitForm F rank
    calc
      (x⁻¹).1ᵀ * splitForm F rank * (x⁻¹).1 =
          (x⁻¹).1ᵀ * (x.1ᵀ * splitForm F rank * x.1) * (x⁻¹).1 := by rw [hx]
      _ = splitForm F rank := ?_
    have h : x.1 * (x⁻¹).1 = 1 := by
      rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
    calc
      _ = (x.1 * (x⁻¹).1)ᵀ * splitForm F rank * (x.1 * (x⁻¹).1) := by
        simp only [Matrix.transpose_mul, mul_assoc]
      _ = _ := by rw [h, Matrix.transpose_one, one_mul, mul_one]

abbrev G (F : Type*) [Field F] (rank : ℕ) := ↥(specialOrthogonal F rank)

def matrix {F : Type*} [Field F] {rank : ℕ} (g : G F rank) :
    Matrix (Index rank) (Index rank) F := g.1.1

def oddSubgroup (F : Type*) [Field F] (rank : ℕ) (v : Index rank → F) :
    Subgroup (G F rank) where
  carrier := {g | matrix g *ᵥ v = v}
  one_mem' := Matrix.one_mulVec _
  mul_mem' := by
    intro x y hx hy
    change x.1.1 *ᵥ v = _ at hx
    change y.1.1 *ᵥ v = _ at hy
    change (x.1 * y.1).1 *ᵥ v = _
    rw [SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hy, hx]
  inv_mem' := by
    intro x hx
    change x.1.1 *ᵥ v = _ at hx
    change (x.1⁻¹).1 *ᵥ v = _
    conv_lhs => rw [← hx]
    rw [Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, Matrix.one_mulVec]

def Admissible {A V : Type*} [Group A] [TopologicalSpace A]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ A V) : Prop :=
  (∀ v : V, ∃ U : Subgroup A, IsOpen (U : Set A) ∧ ∀ a ∈ U, ρ a v = v) ∧
    ∀ U : Subgroup A, IsCompact (U : Set A) → IsOpen (U : Set A) →
      FiniteDimensional ℂ (Representation.invariants (ρ.comp U.subtype))

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (F : Type) [NormedField F]
    [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] (rank : ℕ)
    (v : Index rank → F) (hv : v ⬝ᵥ (splitForm F rank *ᵥ v) ≠ 0)
    (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (G F rank) V)
    (K : Subgroup (G F rank)) (hKc : IsCompact (K : Set (G F rank)))
    (hKo : IsOpen (K : Set (G F rank)))
    (hρ : ρ.IsIrreducible) (hρa : Admissible ρ)
    (hH : Representation.IsIrreducible (ρ.comp (oddSubgroup F rank v).subtype))
    (hHa : Admissible (ρ.comp (oddSubgroup F rank v).subtype)),
    Nontrivial (Representation.invariants (ρ.comp (K ⊓ oddSubgroup F rank v).subtype)) →
      Nontrivial (Representation.invariants (ρ.comp K.subtype)) := by
  sorry

end OMA.S_mo_109620
