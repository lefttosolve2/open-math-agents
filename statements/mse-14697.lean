import Mathlib

/-!
# {t} ∉ t by foundation

The question asks: to prove `{t} ∉ t` using the axiom of foundation.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/14697
-/

namespace OMA.S_mse_14697

theorem main : ∀ t : ZFSet.{0}, ({t} : ZFSet.{0}) ∉ t := by
  sorry

end OMA.S_mse_14697
