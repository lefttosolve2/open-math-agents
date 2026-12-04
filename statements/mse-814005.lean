import Mathlib

/-!
# 1/1999 < (1·3·5···1997)/(2·4·6···1998) < 1/44

The question asks to prove `1/1999 < (1·3·5···1997)/(2·4·6···1998) < 1/44`.
Formalized here with the quotient written as `∏_{k=1}^{999} (2k - 1)/(2k)` over `ℝ`.

Source: https://math.stackexchange.com/questions/814005
-/

namespace OMA.S_mse_814005

theorem main : 1 / 1999 < ∏ k ∈ Finset.Icc (1 : ℕ) 999, ((2 * (k : ℝ) - 1) / (2 * (k : ℝ))) ∧ ∏ k ∈ Finset.Icc (1 : ℕ) 999, ((2 * (k : ℝ) - 1) / (2 * (k : ℝ))) < 1 / 44 := by
  sorry

end OMA.S_mse_814005
