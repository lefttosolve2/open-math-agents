import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# A metric on subsets of the rational primes

Source: https://mathoverflow.net/questions/179242
Credit: @final-boss-from-wish

The distance is the weighted Hamming distance between the membership
functions, with weights given by the logarithms of the zeta Euler factors
The theorem includes the partition identity and the convergence of
`{2, p}` to `{2}` as `p` tends to infinity
-/

open Filter
open scoped Topology

namespace OMA.S_mo_179242

noncomputable def primeWeight (s : ℝ) (p : Nat.Primes) : ℝ :=
  -Real.log (1 - (p : ℝ) ^ (-s))

noncomputable def contribution (s : ℝ) (A B : Set Nat.Primes) (p : Nat.Primes) : ℝ := by
  classical
  exact if (p ∈ A ↔ p ∈ B) then 0 else primeWeight s p

noncomputable def weightedDist (s : ℝ) (A B : Set Nat.Primes) : ℝ :=
  ∑' p : Nat.Primes, contribution s A B p

theorem main : ∀ s : ℝ, 1 < s →
    Summable (primeWeight s) ∧
    (∀ A B, 0 ≤ weightedDist s A B) ∧
    (∀ A B, weightedDist s A B = 0 ↔ A = B) ∧
    (∀ A B, weightedDist s A B = weightedDist s B A) ∧
    (∀ A B C, weightedDist s A C ≤ weightedDist s A B + weightedDist s B C) ∧
    (∀ A B : Set Nat.Primes, Disjoint A B → A ∪ B = Set.univ →
      weightedDist s A B = Real.log (riemannZeta (s : ℂ)).re) ∧
    (let two : Nat.Primes := ⟨2, Nat.prime_two⟩
     ∀ p : ℕ → Nat.Primes,
      Tendsto (fun n => (p n : ℝ)) atTop atTop →
      Tendsto (fun n => weightedDist s {p n, two} {two}) atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_179242
