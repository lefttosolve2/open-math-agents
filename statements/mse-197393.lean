import Mathlib

/-!
# arctan 1 + arctan 2 + arctan 3 = π

The question: why does `arctan 1 + arctan 2 + arctan 3 = π`? Since `2 · 3 > 1` and `2 > 0`, the addition formula gives `arctan 2 + arctan 3 = arctan((2 + 3)/(1 − 6)) + π = arctan(−1) + π = 3π/4`, and `arctan 1 = π/4`.

Source: https://math.stackexchange.com/questions/197393
-/

namespace OMA.S_mse_197393

theorem main : Real.arctan 1 + Real.arctan 2 + Real.arctan 3 = Real.pi := by
  sorry

end OMA.S_mse_197393
