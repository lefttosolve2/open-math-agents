import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2
import Mathlib

/-!
# Small-Prime Factor Bound for `2^a + 1` Relative to Core `c`

If `p ≤ c ∨ r ≤ c`, then `min p r ≤ c`.
-/

namespace Scratch40479H2

theorem small_prime_pair_le_core :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2^a*c
        let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
        ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ≤ c ∨ r ≤ c → min p r ≤ c := by
  intro c _ _ a S _ _ _ _ _ _ _ p r _ _ _ hsmall
  rcases hsmall with h | h
  · exact (min_le_left p r).trans h
  · exact (min_le_right p r).trans h

end Scratch40479H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2.H2 := Scratch40479H2.small_prime_pair_le_core
