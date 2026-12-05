import Mathlib

/-!
# 3 ∤ n if and only if 3 | n^2 - 1

The question asks to prove `3 ∤ n ⟺ 3 ∣ n^2 - 1`. Formalized for every integer `n`.

Source: https://math.stackexchange.com/questions/4246878
-/

namespace OMA.S_mse_4246878

theorem main : ∀ n : ℤ, ¬ (3 : ℤ) ∣ n ↔ (3 : ℤ) ∣ n ^ 2 - 1 := by
  sorry

end OMA.S_mse_4246878
