import Mathlib

/-!
# Four-digit numbers whose digits never decrease

The question asks how many four-digit numbers have each digit at least as large as the previous digit.
Formalized here: among `1000 … 9999`, those whose decimal digits (least significant first) are
non-increasing, i.e. whose digits read left to right never decrease; there are `495`.

Source: https://math.stackexchange.com/questions/4033749
-/

namespace OMA.S_mse_4033749

theorem main : ((Finset.Icc 1000 9999).filter (fun n : ℕ => (Nat.digits 10 n).Pairwise (· ≥ ·))).card = 495 := by
  sorry

end OMA.S_mse_4033749
