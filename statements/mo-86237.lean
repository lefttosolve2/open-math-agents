import Mathlib

/-!
# Detecting linear dependence on multiplicative groups

Source: https://mathoverflow.net/questions/86237

Choose a basis of the rank-two subgroup of the rational points of the split
two-dimensional torus. A proper algebraic subgroup of this torus is contained
in the kernel of a nontrivial algebraic character, so containment is expressed
by a single nonzero pair of integer exponents that works on both generators.
Density means natural density relative to the primes.
-/

namespace OMA.S_mo_86237

open Filter
open scoped Topology

/-- Reduction of a rational unit by its numerator and denominator. -/
def reduceCoordinate (p : ℕ) [Fact p.Prime] (x : ℚˣ) : ZMod p :=
  ((x : ℚ).num : ZMod p) / ((x : ℚ).den : ZMod p)

/-- The reduction of the generated subgroup is defined and cyclic at `p`.
For prime `p`, a nonzero reduced coordinate requires both the numerator
and denominator to be nonzero modulo `p`. -/
def hasCyclicReduction (p : ℕ) [Fact p.Prime] (a b : Fin 2 → ℚˣ) : Prop :=
  ∃ (ha : ∀ i, reduceCoordinate p (a i) ≠ 0)
    (hb : ∀ i, reduceCoordinate p (b i) ≠ 0),
    IsCyclic (Subgroup.closure
      ({fun i => Units.mk0 (reduceCoordinate p (a i)) (ha i),
        fun i => Units.mk0 (reduceCoordinate p (b i)) (hb i)} :
        Set (Fin 2 → (ZMod p)ˣ)))

/-- The number of primes up to `N` at which the subgroup has cyclic reduction. -/
noncomputable def cyclicPrimeCount (a b : Fin 2 → ℚˣ) (N : ℕ) : ℕ :=
  {p : ℕ | p ≤ N ∧ ∃ hp : p.Prime, @hasCyclicReduction p ⟨hp⟩ a b}.ncard

theorem main :
    ∀ (a b : Fin 2 → ℚˣ),
      (∀ m n : ℤ, (∀ i, a i ^ m * b i ^ n = 1) → m = 0 ∧ n = 0) →
      (∃ d : ℝ, 0 < d ∧
        Tendsto (fun N => (cyclicPrimeCount a b N : ℝ) / Nat.primeCounting N)
          atTop (𝓝 d)) →
      ∃ r s : ℤ, (r ≠ 0 ∨ s ≠ 0) ∧
        a 0 ^ r * a 1 ^ s = 1 ∧ b 0 ^ r * b 1 ^ s = 1 := by
  sorry

end OMA.S_mo_86237
