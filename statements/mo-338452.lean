import Mathlib

/-!
# Block coordinates for automorphisms of a finite complex group algebra

Source: https://mathoverflow.net/questions/338452
Credit: @treybeathard-jpg

The algebra is the complex group algebra. We interpret “compact
automorphisms” as a compact subgroup of the complex algebra automorphism
group in its finite-dimensional Lie group topology. The block
description below gives the algebraic classification underlying the
compact classification: compact subgroups are conjugate into the
unitary block conjugations and equal-size block permutations. This
last assertion follows by lifting projective linear action to special
linear action and averaging positive Hermitian forms on the compact
lift. The block coordinates use the ordinary place-independent
matrix-to-linear-map equivalence.
-/

namespace OMA.S_mo_338452

universe u

abbrev Block (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

abbrev Blocks {n : ℕ} (d : Fin n → ℕ) := ∀ i, Block (d i)

abbrev Vec (d : ℕ) := Fin d → ℂ

noncomputable def asEnd (d : ℕ) : Block d ≃ₐ[ℂ] Module.End ℂ (Vec d) :=
  Matrix.toLinAlgEquiv'

def ByBlocks {n : ℕ} (d : Fin n → ℕ) (f : Blocks d ≃ₐ[ℂ] Blocks d) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (T : ∀ j, Vec (d (σ j)) ≃ₗ[ℂ] Vec (d j)),
    (∀ j, d (σ j) = d j) ∧
    ∀ x j, asEnd (d j) (f x j) = (T j).conjAlgEquiv ℂ (asEnd (d (σ j)) (x (σ j)))

open MeasureTheory
open scoped ComplexConjugate Matrix

/-- The invariant-inner-product step used on a determinant-one lift of
each compact stabilizer of a matrix block. -/
def Averaging : Prop :=
  ∀ (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    (m : ℕ) (ρ : H →* Block m), Continuous ρ →
      ∃ B : Vec m → Vec m → ℂ,
        (∀ x y, B y x = conj (B x y)) ∧
        (∀ x y z c, B x (c • y + z) = c * B x y + B x z) ∧
        (∀ x ≠ 0, 0 < (B x x).re) ∧
        (∀ g x y, B (ρ g *ᵥ x) (ρ g *ᵥ y) = B x y)

/-- Any choice of block permutation and compatible linear equivalences
does give an automorphism of the product. -/
def BlocksExist : Prop :=
  ∀ {n : ℕ} (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (T : ∀ j, Vec (d (σ j)) ≃ₗ[ℂ] Vec (d j)),
    ∃ f : Blocks d ≃ₐ[ℂ] Blocks d,
      ∀ x j, asEnd (d j) (f x j) =
        (T j).conjAlgEquiv ℂ (asEnd (d (σ j)) (x (σ j)))
theorem main :
    Averaging.{u} ∧ BlocksExist ∧
    ∀ (G : Type u) [Group G] [Finite G],
      ∃ (n : ℕ) (d : Fin n → ℕ) (_ : MonoidAlgebra ℂ G ≃ₐ[ℂ] Blocks d),
        (∀ i, 0 < d i) ∧ ∀ f, ByBlocks d f := by
  sorry

end OMA.S_mo_338452
