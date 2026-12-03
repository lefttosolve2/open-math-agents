import Mathlib

/-!
# Rearrangements of BANANA not beginning with B

In how many ways can the letters of BANANA be rearranged so the new word does not begin with `B`?
Words are functions from six positions to the letters `B`, `A`, `N` (coded `0`, `1`, `2`) using `B`
once, `A` three times and `N` twice. The count is `50`.

Source: https://math.stackexchange.com/questions/2408180
-/

namespace OMA.S_mse_2408180

theorem main : ((Finset.univ : Finset (Fin 6 → Fin 3)).filter (fun f =>
    (Finset.univ.filter (fun i => f i = 0)).card = 1 ∧ (Finset.univ.filter (fun i => f i = 1)).card = 3 ∧
    (Finset.univ.filter (fun i => f i = 2)).card = 2 ∧ f 0 ≠ 0)).card = 50 := by
  sorry

end OMA.S_mse_2408180
