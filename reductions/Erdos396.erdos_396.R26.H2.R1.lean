import OMAReductions.R_Erdos396_erdos_396_R26
import Mathlib

-- Reduction Erdos396.erdos_396.R26.H2.R1 of step Erdos396.erdos_396.R26.H2
-- Credit: @LiJiaHua1024

/-!
Separates the binary prime `p = 2` from odd primes `3 <= p <= n` in the base-`p` digit-sum
dominance core `OMA.R_Erdos396_erdos_396_R26.H2`:
- `H1`: binary digit-sum simplification reducing the `p = 2` inequality via `s_2(2n) = s_2(n)` to
  `(k + 1) + s_2(n - (k + 1)) <= 2 * s_2(n)`.
- `H2`: reduced simultaneous existence of `n > k` satisfying the simplified binary bound and the
  base-`p` digit-sum dominance inequality for all odd primes `3 <= p <= n`.
-/

namespace OMA.R_Erdos396_erdos_396_R26_H2_R1

open Finset
open scoped BigOperators

/-- Binary prime (`p = 2`) simplification of the base-`p` digit-sum dominance inequality. -/
def H1 : Prop :=
  ∀ k n : ℕ, k < n →
    (k + 1) + (Nat.digits 2 (n - (k + 1))).sum ≤ 2 * (Nat.digits 2 n).sum →
    (k + 1) + (Nat.digits 2 (n - (k + 1))).sum + (Nat.digits 2 (2 * n)).sum ≤
      3 * (Nat.digits 2 n).sum

/-- Reduced binary and odd-prime (`3 <= p <= n`) base-`p` digit-sum dominance core. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    (k + 1) + (Nat.digits 2 (n - (k + 1))).sum ≤ 2 * (Nat.digits 2 n).sum ∧
    ∀ p : ℕ, p.«Prime» → 3 ≤ p → p ≤ n →
      (k + 1) + (Nat.digits p (n - (k + 1))).sum + (Nat.digits p (2 * n)).sum ≤
        3 * (Nat.digits p n).sum

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R26.H2 := by
  intro h1 h2 k
  dsimp only [H1, H2, OMA.R_Erdos396_erdos_396_R26.H2] at h1 h2 ⊢
  obtain ⟨n, hkn, hbin, hodd⟩ := h2 k
  refine ⟨n, hkn, fun p hp hpn => ?_⟩
  by_cases hp2 : p = 2
  · subst hp2
    exact h1 k n hkn hbin
  · have hp3 : 3 ≤ p := by
      have hp2le : 2 ≤ p := hp.two_le
      omega
    exact hodd p hp hp3 hpn

end OMA.R_Erdos396_erdos_396_R26_H2_R1
