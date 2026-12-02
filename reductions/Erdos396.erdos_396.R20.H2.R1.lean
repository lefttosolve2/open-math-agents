import OMAReductions.R_Erdos396_erdos_396_R20
import Mathlib

-- Reduction Erdos396.erdos_396.R20.H2.R1 of step Erdos396.erdos_396.R20.H2
-- Credit: @LiJiaHua1024

/-!
Splits the factor-wise central-binomial divisibility core along the prime
threshold `p <= k` versus `k < p`:
- `H1`: for every `i <= k < n`, `(n - i) * k.factorial` divides
  `n.centralBinom` whenever every prime `p <= k` satisfies
  `(n - i).factorization p + (k.factorial).factorization p <= (n.centralBinom).factorization p`
  and every prime `k < p` satisfies
  `(n - i).factorization p <= (n.centralBinom).factorization p` (since `k < p`
  forces `(k.factorial).factorization p = 0`);
- `H2`: existence for every `k` of `n > k` satisfying both prime-valuation
  bands uniformly across all `i <= k`.
-/

namespace OMA.R_Erdos396_erdos_396_R20_H2_R1

open Finset
open scoped BigOperators

/-- Prime-valuation criterion for `(n - i) * k.factorial ∣ n.centralBinom`,
splitting primes at `p <= k` (where `k.factorial` contributes) versus `k < p`
(where `(k.factorial).factorization p = 0`). -/
def H1 : Prop :=
  ∀ k n i : ℕ, k < n → i ≤ k →
    (∀ p : ℕ, p.«Prime» → p ≤ k →
      (n - i).factorization p + (k.factorial).factorization p ≤
        (n.centralBinom).factorization p) →
    (∀ p : ℕ, p.«Prime» → k < p →
      (n - i).factorization p ≤ (n.centralBinom).factorization p) →
    (n - i) * k.factorial ∣ n.centralBinom

/-- Factor-wise central-binomial valuation core split across small primes
`p <= k` and large primes `k < p`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    ∀ i : ℕ, i ≤ k →
      (∀ p : ℕ, p.«Prime» → p ≤ k →
        (n - i).factorization p + (k.factorial).factorization p ≤
          (n.centralBinom).factorization p) ∧
      (∀ p : ℕ, p.«Prime» → k < p →
        (n - i).factorization p ≤ (n.centralBinom).factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R20.H2 := by
  dsimp only [H1, H2, OMA.R_Erdos396_erdos_396_R20.H2]
  intro h1 h2 _hsand k
  obtain ⟨n, hkn, hall⟩ := h2 k
  refine ⟨n, hkn, ?_⟩
  intro i hik
  obtain ⟨hsmall, hlarge⟩ := hall i hik
  exact h1 k n i hkn hik hsmall hlarge

end OMA.R_Erdos396_erdos_396_R20_H2_R1
