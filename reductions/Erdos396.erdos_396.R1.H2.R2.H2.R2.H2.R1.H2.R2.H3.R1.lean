import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2
import Mathlib

/-!
# Extending the smooth-prefix congruence to `2 k` for `Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R2.H3`

* `H1`: Any `n` satisfying `p ^ (k + 1) ∣ n + 1` for primes `p ≤ k + 1` (with `5 ≤ k`) automatically satisfies `k + 1 ≤ n` via `p = 2`.
* `H2`: If a prime `p > k + 1` divides `n + 1`, then for every `i ≤ k` (with `k + 1 ≤ n`), `p` cannot divide `n - i` since `(n + 1) - (n - i) = i + 1 < p`, so `(n - i).factorization p = 0`.
* `H3`: The remaining core where `k + 1 ≤ n` is dropped and the middle-prime Kummer carry bound (`k + 1 < p ≤ 2 * k`) is replaced by `p ∣ n + 1`.
-/

-- Credit: @ALavault

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2_H3_R1

def H1 : Prop :=
  ∀ k n : ℕ, 5 ≤ k →
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) →
    k + 1 ≤ n

def H2 : Prop :=
  ∀ p k n i : ℕ, p.Prime → k + 1 ≤ n → k + 1 < p → i ≤ k → p ∣ n + 1 →
    (n - i).factorization p = 0

def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ,
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → p ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      (n - i).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * ((n - i) / p ^ (n - i).factorization p)))).filter
          (fun j => p ^ j ≤ 2 * (((n - i) / p ^ (n - i).factorization p) % p ^ j))).card)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2.H3 := by
  intro h1 h2 h3 k hk
  obtain ⟨n, hsmall, hmid, hbig⟩ := h3 k hk
  have hkn : k + 1 ≤ n := h1 k n hk hsmall
  refine ⟨n, hkn, hsmall, ?_, hbig⟩
  intro p hp hpk1 hp2k i hi
  rw [h2 p k n i hp hkn hpk1 hi (hmid p hp hpk1 hp2k)]
  exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2_H3_R1
