import Mathlib

/-!
# A234962: primes missing from the tree generated at A234960

Source: https://oeis.org/A234962 and https://oeis.org/A234960
Credit: @sturdy4days

Start with 2. Each generated prime p gives the primes immediately below and
above 2p. A234962 lists the primes this process never reaches. Its conjectured
relative density one is complementary to Kimberling's density-zero conjecture
for the generated primes. The tree definitions follow Sudharsan Rajendiran's
A234960 statement in this repository. Both counts include the endpoint x.
-/

namespace OMA.S_oeis_a234962

/-- Greatest prime strictly below twice a generated prime. -/
def lowerChild (p : ℕ) : ℕ := Nat.findGreatest Nat.Prime (2 * p - 1)

/-- Least prime strictly above twice a generated prime. -/
noncomputable def upperChild (p : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (2 * p + 1))

/-- The least set containing the root and closed under both child operations. -/
def generated : Set ℕ :=
  ⋂₀ {S : Set ℕ | 2 ∈ S ∧ ∀ p ∈ S, lowerChild p ∈ S ∧ upperChild p ∈ S}

theorem main :
    Filter.Tendsto
      (fun x : ℕ => ({p : ℕ | p.Prime ∧ p ∉ generated ∧ p ≤ x}.ncard : ℝ) /
        (Nat.primeCounting x : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a234962
