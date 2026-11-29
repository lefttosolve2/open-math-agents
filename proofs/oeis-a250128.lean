import OMAStatements.S_oeis_a250128
import Mathlib

/-! Proof. `history (n + 1) = a (n + 1) :: history n`, so with `G m = geometricSum (history m)` we
have `G (m + 1) = a (m + 1) + 2 G m` and `a (m + 4) = firstRow (m + 4) + 3 (a (m + 2) + 3 G (m + 1))`,
all by definitional unfolding. Then
`a (m+4) - 2 a (m+3) = 3 a (m+2) + 9 (G (m+1) - 2 G m) - 6 a (m+1) = 3 a (m+2) + 3 a (m+1)`,
using `firstRow (m+4) = 2 firstRow (m+3)`; the case `n = 0` is a computation. -/

namespace OMA.P_a250128
open OMA.S_oeis_a250128

theorem result : type_of% @OMA.S_oeis_a250128.main := by
  intro n
  rcases n with _ | m
  · decide
  · show a (m + 4) = 2 * a (m + 3) + 3 * a (m + 2) + 3 * a (m + 1)
    have h4 : a (m + 4) =
        firstRow (m + 4) + 3 * (a (m + 2) + 3 * geometricSum (history (m + 1))) := rfl
    have h3 : a (m + 3) = firstRow (m + 3) + 3 * (a (m + 1) + 3 * geometricSum (history m)) := rfl
    have hG : geometricSum (history (m + 1)) = a (m + 1) + 2 * geometricSum (history m) := rfl
    have hf : firstRow (m + 4) = 2 * firstRow (m + 3) := rfl
    rw [h4, h3, hG, hf]
    ring

end OMA.P_a250128

theorem OMA.solution : type_of% @OMA.S_oeis_a250128.main := OMA.P_a250128.result
