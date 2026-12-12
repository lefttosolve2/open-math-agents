import OMAReductions.R_Gilbreath_gilbreath_conjecture_R3

-- Reduction Gilbreath.gilbreath_conjecture.R3.H4.R1 of step Gilbreath.gilbreath_conjecture.R3.H4.
-- Credit: @scootermi
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# The typical window from fast decay plus a gap bound

The step asks that, for `n ≥ 500`, every entry `d R c` with `R = ⌊√n⌋ + 100` in a window of
the cone of `(n, 1)` is at most `2`. Under the step's hypotheses `1 ≤ c` and `c + R ≤ n + 1`,
so the row-`1` base of the triangle of `d R c` is the columns `c, ..., c + R - 1`, all in
`[1, n]`. This file splits the statement into array dynamics and number theory.

* `H1` (decay): once the depth `k` exceeds the largest row-`1` entry of the base of `(k, c)`
  by `128`, the entry `d k c` is at most `2`. Checked numerically (outside Lean) for all
  columns `c < 10^7`: the depth after which a column stays `≤ 2` is always smaller than
  `128 + max(d 1 c, ..., d 1 (c + 127))`, with margin at least `22`.
* `H2` (gap bound): for `n ≥ 10000` every prime gap `p_{j+1} - p_j` with `1 ≤ j ≤ n` is at most
  `⌊√n⌋ - 28`. This is implied by Cramér-type bounds `p_{j+1} - p_j = O(log² p_j)`, and
  checked numerically (outside Lean) for all `10000 ≤ n ≤ 5 · 10^7`.
* `H3` (finite range): the step's statement for `500 ≤ n < 10000`, a finite computation.
-/

namespace OMA.R_Gilbreath_gilbreath_conjecture_R3_H4_R1

open Gilbreath

/-- Decay: for `k ≥ 1`, if `k ≥ d 1 t + 128` for every column `t` of the row-`1` base `c, ..., c+k-1` of
`(k, c)`, then `d k c ≤ 2`. -/
def H1 : Prop :=
  ∀ k c : ℕ, 1 ≤ k → 1 ≤ c → (∀ t, c ≤ t → t < c + k → Gilbreath.d 1 t + 128 ≤ k) →
    Gilbreath.d k c ≤ 2

/-- Gap bound (Cramér-implied): for `n ≥ 10000` and `1 ≤ j ≤ n`,
`p_{j+1} - p_j + 128 ≤ ⌊√n⌋ + 100`. -/
def H2 : Prop :=
  ∀ n j : ℕ, 10000 ≤ n → 1 ≤ j → j ≤ n → Gilbreath.d 1 j + 128 ≤ Nat.sqrt n + 100

/-- Finite range: the typical-window statement for `500 ≤ n < 10000`. -/
def H3 : Prop :=
  ∀ n c : ℕ, 500 ≤ n → n < 10000 → 1 ≤ c → c + (Nat.sqrt n + 100) ≤ n + 1 →
    2 * c + (Nat.sqrt n + 100) ≤ n + 2 +
      (Nat.sqrt (Nat.sqrt (n + 2)) + 64) * (2 * (Nat.sqrt (Gilbreath.d 0 (n + 1)) + 1) * (Nat.log 2 (Gilbreath.d 0 (n + 1)) + 1)) →
    n + 2 ≤ 2 * c + (Nat.sqrt n + 100) +
      (Nat.sqrt (Nat.sqrt (n + 2)) + 64) * (2 * (Nat.sqrt (Gilbreath.d 0 (n + 1)) + 1) * (Nat.log 2 (Gilbreath.d 0 (n + 1)) + 1)) →
    Gilbreath.d (Nat.sqrt n + 100) c ≤ 2

theorem main : H1 → H2 → H3 → OMA.R_Gilbreath_gilbreath_conjecture_R3.H4 := by
  intro hd hg hs n c hn hc hcR hw1 hw2
  by_cases hsm : n < 10000
  · exact hs n c hn hsm hc hcR hw1 hw2
  · exact hd (Nat.sqrt n + 100) c (by omega) hc
      (fun t ht1 ht2 => hg n t (by omega) (by omega) (by omega))

end OMA.R_Gilbreath_gilbreath_conjecture_R3_H4_R1
