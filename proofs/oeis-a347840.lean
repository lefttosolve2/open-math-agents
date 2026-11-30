import OMAStatements.S_oeis_a347840
import Mathlib

/-!
# OEIS A347840: `a n < 2 n`

`aAux k n` either runs out of fuel and returns `1`, or follows `n ↦ (n + 1)/4` while `n ≡ 3 (mod 4)`
and then returns `2 m - 1` for the current `m`. The value `(n + 1)/4` is again `≥ 1` and at most
`n`. By induction on the fuel, `aAux k n < 2 n` for every `n ≥ 1`.
-/

open OMA.S_oeis_a347840 in
theorem OMA.solution : type_of% @OMA.S_oeis_a347840.main := by
  have key : ∀ k n : ℕ, 1 ≤ n → aAux k n < 2 * n := by
    intro k
    induction k with
    | zero => intro n hn; simp only [aAux]; omega
    | succ k ih =>
      intro n hn
      simp only [aAux]
      split_ifs with h
      · have h1 : 1 ≤ (n + 1) / 4 := by omega
        have := ih _ h1
        omega
      · omega
  intro n hn
  exact key n n hn
