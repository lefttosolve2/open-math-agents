import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H3_R1
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.IsPrimePow
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith

/-!
Reduction `Erdos1160.erdos_1160.variants.sum.R2.H2.R2.H3.R1.H1.R1` of the `n ≡ 2 (mod 4)` step
`Erdos1160.erdos_1160.variants.sum.R2.H2.R2.H3.R1.H1`.

Writing `n = 2 * q` with `Odd q` and `q < 2 ^ (m - 1)`:
* `H1`: General odd-index-2 reduction `g (2 * q) ≤ g q * q ^ (Nat.log 2 q)` for all odd `q ≥ 1`
  (via Cayley's sign homomorphism `G →* ℤˣ`, splitting `G ≃* N ⋊_α C₂` with `|N| = q`, and
  bounding `|Aut(N)| ≤ q ^ (Nat.log 2 q)` from a `(Nat.log 2 q)`-element generating set).
* `H2`: All odd prime-power cofactors `q = p ^ a` (`IsPrimePow q`, `q < 2 ^ (m - 1)`) satisfy
  `g q * q ^ (Nat.log 2 q) ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))` eventually (via the elementary
  central-series bound `g (p ^ a) ≤ p ^ ((a ^ 3 - a) / 6)`, `3 ^ 19 > 2 ^ 30`, and Higman).
* `H3`: Cubic Cayley small orders `14 * (2 * q) * (Nat.log 2 (2 * q) + 1) ^ 2 ≤ (m - 2) ^ 3`
  and all odd semiprime cofactors `q = p * r` (`g (2 * p * r) ≤ 6`) eventually satisfy
  `g (2 * q) ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))`.
* `H4`: Remaining odd composite non-prime-power cofactors `q` (`Ω(q) ≥ 3`, above cubic cutoff).
-/

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H3_R1_H1_R1

/-- Index-2 semidirect product bound for all odd `q ≥ 1`. -/
def H1 : Prop :=
  ∀ q : ℕ, Odd q → 1 ≤ q → g (2 * q) ≤ g q * q ^ (Nat.log 2 q)

/-- All odd prime-power cofactors `q = p ^ a < 2 ^ (m - 1)` satisfy the target bound. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ q : ℕ, Odd q → 1 ≤ q → q < 2 ^ (m - 1) → IsPrimePow q →
    g q * q ^ (Nat.log 2 q) ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

/-- Cubic Cayley small orders and all `n = 2 * p * r` (`p < r` odd primes) satisfy the target bound. -/
def H3 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ q : ℕ, Odd q → 1 ≤ q → q < 2 ^ (m - 1) → ¬ IsPrimePow q →
    (14 * (2 * q) * (Nat.log 2 (2 * q) + 1) ^ 2 ≤ (m - 2) ^ 3 ∨
      (∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p < r ∧ q = p * r)) →
    g (2 * q) ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

/-- Remaining odd composite non-prime-power cofactors `q` (`Ω(q) ≥ 3`, above cubic threshold). -/
def H4 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ q : ℕ, Odd q → 1 ≤ q → q < 2 ^ (m - 1) → ¬ IsPrimePow q →
    (m - 2) ^ 3 < 14 * (2 * q) * (Nat.log 2 (2 * q) + 1) ^ 2 →
    (∀ p r : ℕ, p.Prime → r.Prime → p < r → q ≠ p * r) →
    g q * q ^ (Nat.log 2 q) ≤ 2 ^ (m - 1) * g (2 ^ (m - 2))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H3_R1.H1 := by
  intro h1 h2 h3 h4
  filter_upwards [h2, h3, h4, eventually_ge_atTop 2] with m hm2 hm3 hm4 hm2_ge
  intro n hn _ _ _ hmod4
  have hn_lt : n < 2 ^ m := (Finset.mem_Ico.mp hn).2
  let q := n / 2
  have hnq : n = 2 * q := by dsimp [q]; omega
  have hq_odd : Odd q := ⟨n / 4, by dsimp [q]; omega⟩
  have hq_pos : 1 ≤ q := by dsimp [q]; omega
  have hq_lt : q < 2 ^ (m - 1) := by
    have hm1 : (m - 1) + 1 = m := by omega
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      calc 2 ^ m = 2 ^ ((m - 1) + 1) := congrArg (2 ^ ·) hm1.symm
        _ = 2 * 2 ^ (m - 1) := by rw [pow_succ, Nat.mul_comm]
    omega
  rw [hnq]
  by_cases hpp : IsPrimePow q
  · exact (h1 q hq_odd hq_pos).trans (hm2 q hq_odd hq_pos hq_lt hpp)
  by_cases hsmall : 14 * (2 * q) * (Nat.log 2 (2 * q) + 1) ^ 2 ≤ (m - 2) ^ 3
  · exact hm3 q hq_odd hq_pos hq_lt hpp (.inl hsmall)
  by_cases hsemi : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p < r ∧ q = p * r
  · exact hm3 q hq_odd hq_pos hq_lt hpp (.inr hsemi)
  exact (h1 q hq_odd hq_pos).trans
    (hm4 q hq_odd hq_pos hq_lt hpp (by omega) (fun p r hp hr hpr hqeq => hsemi ⟨p, r, hp, hr, hpr, hqeq⟩))

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H3_R1_H1_R1
