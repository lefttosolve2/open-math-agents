import Mathlib

/-!
# Kubilius model in higher sieve dimension?

Source: https://mathoverflow.net/questions/371011
Credit: @bufoproover

Let κ be a positive integer and let a₁, …, aκ be fixed integers, with no
distinctness assumption. For real x ≥ 1, choose n uniformly from the positive
integers at most x. For every prime p ≤ y and every label 1 ≤ i ≤ κ, record
whether n is congruent to aᵢ modulo p. The label i is represented by i - 1 in
`Fin κ`, and true and false represent 1 and 0.

In the Kubilius-type model, choose one uniform residue modulo each prime
p ≤ y, independently across primes, and use that same residue for all labels
at p. Thus coincident residues retain all their labels. The total variation
distance between the two joint laws is half the sum, over all Boolean arrays
on the prime and label indices, of the absolute differences of their point
masses.

Take real y > 1 so that the logarithmic ratios are defined. Write
u = log x / log y and uκ = log x / (κ log y). Can the total variation distance
be bounded by O(exp(-c uκ)), by O(uκ^(-c uκ) + x^(-c)), or by
O(exp(-c u) + x^(-c))? An affirmative answer means that at least one of these
three estimates holds: for every positive κ there are positive constants C
and c, allowed to depend on κ only, such that the distance is at most C times
the corresponding expression for every list of integers and every x and y
in the stated ranges. Real powers use the convention 0^0 = 1 at x = 1.
-/

namespace OMA.S_mo_371011

open scoped BigOperators

abbrev PrimeIndex (y : ℝ) := ↥(Nat.primesLE (Nat.floor y))

abbrev Pattern (κ : ℕ) (y : ℝ) := PrimeIndex y → Fin κ → Bool

def labels {κ p : ℕ} (a : Fin κ → ℤ) (r : ZMod p) : Fin κ → Bool :=
  fun i => decide (r = (a i : ZMod p))

noncomputable def empiricalMass {κ : ℕ} (x y : ℝ) (a : Fin κ → ℤ)
    (b : Pattern κ y) : ℝ := by
  classical
  exact (((Finset.Icc 1 (Nat.floor x)).filter
    (fun n : ℕ => (fun p : PrimeIndex y => labels a (n : ZMod p.val)) = b)).card : ℝ) /
    (Nat.floor x : ℝ)

noncomputable def modelMass {κ : ℕ} (y : ℝ) (a : Fin κ → ℤ)
    (b : Pattern κ y) : ℝ := by
  classical
  exact ∏ p : PrimeIndex y,
    (((Finset.univ.filter (fun r : Fin p.val =>
      labels a (r.val : ZMod p.val) = b p)).card : ℝ) / (p.val : ℝ))

noncomputable def totalVariation {κ : ℕ} (x y : ℝ) (a : Fin κ → ℤ) : ℝ := by
  classical
  exact (∑ b : Pattern κ y, |empiricalMass x y a b - modelMass y a b|) / 2

def HasBound (f : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ κ : ℕ, 0 < κ →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (a : Fin κ → ℤ) (x y : ℝ), 1 ≤ x → 1 < y →
        let u := Real.log x / Real.log y
        let uκ := Real.log x / ((κ : ℝ) * Real.log y)
        totalVariation x y a ≤ C * f c x u uκ

theorem main :
    HasBound (fun c _ _ uκ => Real.exp (-c * uκ)) ∨
      HasBound (fun c x _ uκ => Real.rpow uκ (-c * uκ) + Real.rpow x (-c)) ∨
      HasBound (fun c x u _ => Real.exp (-c * u) + Real.rpow x (-c)) := by
  sorry

end OMA.S_mo_371011
