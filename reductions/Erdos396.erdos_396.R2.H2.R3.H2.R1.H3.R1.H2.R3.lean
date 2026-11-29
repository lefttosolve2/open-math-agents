import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1
import Mathlib

/-!
# Cofactor Central-Binomial Divisibility Reduction (`R3`) for `Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H2`

We replace the existential shifted-residue carry inequality
`∃ j ≥ 1, p ^ (j + 1) ≤ 2 * (p * (q % p ^ j) + i)` on the cofactor `q = (n - i) / p` by the
clean divisibility predicate `p ∣ q.centralBinom`:
1. (`H1`) Any upper-half base-`p` digit `r` of `q` (`p ≤ 2 * ((q / p ^ r) % p)`) yields
   `p ^ (r + 2) ≤ 2 * (p * (q % p ^ (r + 1)) + i)`.
2. (`H2`) By Kummer's theorem, `p ∣ q.centralBinom` guarantees an upper-half base-`p` digit `r`
   of `q` satisfying `p ≤ 2 * ((q / p ^ r) % p)`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3

open Finset

/-- Upper-half base-`p` digit of `q` forces the shifted cofactor carry inequality at `j = r + 1`. -/
def H1 : Prop :=
  ∀ p q i r : ℕ, p.Prime → p ≤ 2 * ((q / p ^ r) % p) →
    p ^ (r + 2) ≤ 2 * (p * (q % p ^ (r + 1)) + i)

/-- Kummer converse: `p ∣ q.centralBinom` implies `q` has an upper-half base-`p` digit. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → p ∣ q.centralBinom → ∃ r : ℕ, p ≤ 2 * ((q / p ^ r) % p)

/-- Open core: exceptional-set bound with central-binomial divisibility on the cofactor `(n - i) / p`. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        p ∣ ((M * (t + 1) - 1 - i) / p).centralBinom

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 k
  obtain ⟨B, hkB, hM_all⟩ := h3 k
  refine ⟨B, hkB, fun M hM hMsmooth => ?_⟩
  obtain ⟨T, E, hET, hcard, hcb⟩ := hM_all M hM hMsmooth
  refine ⟨T, E, hET, hcard, fun t ht htE p hp hpB i hik hpdvd => ?_⟩
  obtain ⟨r, hr⟩ := h2 p ((M * (t + 1) - 1 - i) / p) hp (hcb t ht htE p hp hpB i hik hpdvd)
  exact ⟨r + 1, Nat.succ_pos r, h1 p ((M * (t + 1) - 1 - i) / p) i r hp hr⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3
