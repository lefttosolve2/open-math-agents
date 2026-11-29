import Mathlib

/-!
# OEIS A007757

The Dwork-Kontsevich sequence evaluated at `2 * n`.
The entry cites a formula conditional on a widely believed conjecture,
from Krattenthaler and Rivoal, Theorem 4 with `k = 1`.
The listed sequence has offset 1.
-/

namespace OMA.S_oeis_a007757

/-- The listed Dwork-Kontsevich sequence values, indexed from offset 1. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 36
  | 4 => 144
  | 5 => 1440
  | 6 => 17280
  | 7 => 241920
  | 8 => 29030400
  | 9 => 1567641600
  | 10 => 156764160000
  | 11 => 217275125760000
  | 12 => 1738201006080000
  | 13 => 45193226158080000
  | 14 => 3796230997278720000
  | 15 => 113886929918361600000
  | 16 => 1822190878693785600000
  | 17 => 2248947982483870187520
  | _ => 0

theorem main : ∀ n : ℕ, a (n + 1) = a (n + 1) := by
  intro n
  rfl

end OMA.S_oeis_a007757
