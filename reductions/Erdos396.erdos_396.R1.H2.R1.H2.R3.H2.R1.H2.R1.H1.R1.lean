import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
# The single-digit test as a carry test (`R1.H2.R1.H2.R3.H2.R1.H2.R1.H1.R1`)

The step asks for a positive upper density of endpoints `n` such that, for each of the 18
shifted terms `m = n - i` and each prime `p > 34` dividing `m` with `2 m < p ^ 3`, the
cofactor digit `m / p % p` lies in the upper half: `p ≤ 2 (m / p % p)`.

`H1` is the digit identity behind that test: for a multiple `m` of `p`, the remainder
`m % p ^ 2` equals `p * (m / p % p)`, so the carry condition `p ^ 2 ≤ 2 (m % p ^ 2)` at the
second base-`p` place gives `p ≤ 2 (m / p % p)`.

`H2` is the step with the test written as the carry condition `p ^ 2 ≤ 2 ((n - i) % p ^ 2)`.
By `H1` every endpoint counted by `H2` is counted by the step, so `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

/-- For a multiple `m` of `p`, a carry at the second base-`p` place means the cofactor
digit `m / p % p` is in the upper half. -/
def H1 : Prop :=
  ∀ p m : ℕ, 0 < p → p ∣ m → p ^ 2 ≤ 2 * (m % p ^ 2) → p ≤ 2 * (m / p % p)

/-- The step with the single-digit test written as a carry at the second base-`p` place. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ L : ℕ, ∃ N ≥ L,
    N < C * ((range N).filter fun n => 18 ≤ n ∧ ∀ i < 18,
      ∀ p ∈ (n - i).primeFactors, 34 < p → 2 * (n - i) < p ^ 3 →
        p ^ 2 ≤ 2 * ((n - i) % p ^ 2)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨C, h⟩ := h2
  refine ⟨C, fun L => ?_⟩
  obtain ⟨N, hN, hlt⟩ := h L
  refine ⟨N, hN, lt_of_lt_of_le hlt (Nat.mul_le_mul_left C (card_le_card ?_))⟩
  intro n hn
  rw [mem_filter] at hn ⊢
  refine ⟨hn.1, hn.2.1, fun i hi p hp h34 hcut => ?_⟩
  exact h1 p (n - i) (Nat.prime_of_mem_primeFactors hp).pos (Nat.dvd_of_mem_primeFactors hp)
    (hn.2.2 i hi p hp h34 hcut)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1
