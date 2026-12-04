import Mathlib

/-!
# A woman first and a man last forces a man right behind a woman

The question asks to prove by induction that if people stand in a line, the first is a woman and the last is a man, then somewhere a man stands directly behind a woman.
Formalized here with positions `0, …, n` and `w i = true` meaning the person at position `i` is a woman: if `w 0 = true` and `w n = false` then some `i < n` has `w i = true` and `w (i+1) = false`.

Source: https://math.stackexchange.com/questions/1767455
-/

namespace OMA.S_mse_1767455

theorem main : ∀ (n : ℕ) (w : ℕ → Bool), w 0 = true → w n = false → ∃ i < n, w i = true ∧ w (i + 1) = false := by
  sorry

end OMA.S_mse_1767455
