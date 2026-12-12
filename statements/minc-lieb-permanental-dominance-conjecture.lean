import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RepresentationTheory.Character

/-!
# Lieb's permanental dominance conjecture

Source: https://yair-lavi.com/mincs-list/conjecture-42/
Credit: @shayan621993

The source compares real values. For a Hermitian matrix, inversion of the
permutation conjugates its matrix product. For the generalized matrix
function it also conjugates the character, so both sides are real.
Mathlib's permanent uses the transposed indexing, which gives the same sum
by inversion of the summation permutation.
-/

-- uses note #2410430

namespace OMA.S_minc_lieb_permanental_dominance_conjecture

open scoped BigOperators Classical ComplexOrder

universe u

/-- The generalized matrix function attached to a subgroup and a character. -/
noncomputable def generalizedMatrixFunction {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (χ : G → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ σ : G, χ σ * ∏ i : Fin n, A i ((σ : Equiv.Perm (Fin n)) i)

theorem main :
    ∀ (n : ℕ), 1 ≤ n → ∀ (G : Subgroup (Equiv.Perm (Fin n)))
      (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
      (ρ : Representation ℂ G V) (A : Matrix (Fin n) (Fin n) ℂ),
      A.PosSemidef →
        (generalizedMatrixFunction G ρ.character A).re ≤ (ρ.character 1 * A.permanent).re := by
  sorry

end OMA.S_minc_lieb_permanental_dominance_conjecture
