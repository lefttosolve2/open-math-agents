import OMAStatements.S_oeis_a279141
import Mathlib

/-!
Reduction of oeis-a279141: split the recurrence claim from the generating-function
identity.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a279141_R2

open OMA.S_oeis_a279141
open PowerSeries

def H1 : Prop :=
  ∀ n : ℕ, 16 ≤ n →
    (a n : ℚ) = -a (n - 1) + a (n - 3) + a (n - 4) + 100000000 * a (n - 8) +
      100000000 * a (n - 9) - 100000000 * a (n - 11) - 100000000 * a (n - 12)

def H2 : Prop :=
  PowerSeries.mk (fun n => (a n : ℚ)) *
      (100000000 * X ^ 12 + 100000000 * X ^ 11 - 100000000 * X ^ 9 - 100000000 * X ^ 8 -
        X ^ 4 - X ^ 3 + X + 1 : PowerSeries ℚ) =
    -11100 * X ^ 15 - 1000 * X ^ 14 + 111000000 * X ^ 13 + 10000000 * X ^ 12 + 11100 * X ^ 9 +
      1001000 * X ^ 8 + 1000000 * X ^ 7 + 1010000 * X ^ 6 + 10000 * X ^ 5 + 10100 * X ^ 4 +
      100 * X ^ 3 + 101 * X ^ 2 + X + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279141.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a279141_R2
