import Mathlib

/-!
# Off-diagonal online size Ramsey numbers for paths

Source: https://arxiv.org/abs/2310.09377
-- Credit: @max-otc

Claim: the online size Ramsey number satisfies
`r̃(P_4, P_n) = ⌈7n/5⌉ - 1` for all `n ≥ 10`.

Game: it is played on the edge set of `K_ℕ`. In every round Builder selects a not yet coloured
edge (an unordered pair of distinct natural numbers) and Painter colours it red or blue.
Builder's goal is to force a red path `P_k` on `k` vertices or a blue path `P_n` on `n`
vertices as soon as possible. `r̃(P_k, P_n)` is the number of rounds when both play optimally.

Conventions: the colouring state is a pair of finsets of edges `(R, B)` (red and blue).
`HasPath k E` says `E` contains a path on `k` vertices (an injective `f : Fin k → ℕ` with
consecutive vertices joined by edges of `E`). `CanForce k n t R B` says Builder has a strategy
that ends the game (red `P_k` or blue `P_n` present) within `t` further rounds, whatever
Painter does. `onlineRamsey k n` is the least such `t` starting from the empty colouring.
-/

namespace OMA.S_arxiv_2310_09377

/-- `E` contains a path on `k` vertices. -/
def HasPath (k : ℕ) (E : Finset (Sym2 ℕ)) : Prop :=
  ∃ f : Fin k → ℕ, Function.Injective f ∧
    ∀ i j : Fin k, j.val = i.val + 1 → s(f i, f j) ∈ E

/-- Builder can force a red `P_k` or a blue `P_n` within `t` more rounds from the
position with red edges `R` and blue edges `B`. -/
def CanForce (k n : ℕ) : ℕ → Finset (Sym2 ℕ) → Finset (Sym2 ℕ) → Prop
  | 0, R, B => HasPath k R ∨ HasPath n B
  | t + 1, R, B =>
      HasPath k R ∨ HasPath n B ∨
        ∃ e : Sym2 ℕ, ¬ e.IsDiag ∧ e ∉ R ∧ e ∉ B ∧
          CanForce k n t (insert e R) B ∧ CanForce k n t R (insert e B)

/-- The online size Ramsey number `r̃(P_k, P_n)`: the least number of rounds in which
Builder can force the game to end. -/
noncomputable def onlineRamsey (k n : ℕ) : ℕ :=
  sInf {t : ℕ | CanForce k n t ∅ ∅}

theorem main : ∀ n : ℕ, 10 ≤ n →
    onlineRamsey 4 n = ⌈(7 * (n : ℚ)) / 5⌉₊ - 1 := by
  sorry

end OMA.S_arxiv_2310_09377
