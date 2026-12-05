import OMAReductions.R_mo_507228_R3

-- Reduction mo-507228.R3.H1.R1 of step mo-507228.R3.H1
-- Credit: @UberMetroid

open OMA.S_mo_507228 OMA.R_mo_507228_R3

namespace OMA.R_mo_507228_R3_H1_R1

/-- Finite range: the least sum `N0 = k + Σ_{p|k!} (p^{v_p(k!)} - 1)` plus any
`d ≤ (k - |P|) * (k - 1)` is attainable, by keeping the maximal prime powers of
`k!` in `|P|` slots and filling the other slots with values `1..k` (all dividing
`k!`, so the LCM stays `k!`). -/
def H1 : Prop := ∀ (k d : ℕ), 1 ≤ k → d ≤ (k - k.factorial.primeFactors.card) * (k - 1) →
    sumWithLcm k ((k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) + d)

/-- Tail: above the filled range, one step preserves attainability. -/
def H2 : Prop := ∀ (k n : ℕ), 5 ≤ k →
    (k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) +
      (k - k.factorial.primeFactors.card) * (k - 1) ≤ n →
    sumWithLcm k n → sumWithLcm k (n + 1)

theorem main : H1 → H2 → OMA.R_mo_507228_R3.H1 := by
  intro h1 h2 k n hk hn
  by_cases hlt : n <
      (k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) +
        (k - k.factorial.primeFactors.card) * (k - 1)
  · have hge : (k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) ≤ n + 1 := by
      have hleast := (isLeast_sumWithLcm k).2 hn
      omega
    have hd : (n + 1) - (k + ∑ p ∈ k.factorial.primeFactors,
        (p ^ k.factorial.factorization p - 1)) ≤ (k - k.factorial.primeFactors.card) * (k - 1) := by
      omega
    have h := h1 k ((n + 1) - (k + ∑ p ∈ k.factorial.primeFactors,
      (p ^ k.factorial.factorization p - 1))) (by omega) hd
    rwa [Nat.add_sub_cancel' hge] at h
  · exact h2 k n hk (by omega) hn

end OMA.R_mo_507228_R3_H1_R1
