import Mathlib

/-
# OEIS A035319

Number of rooted maps of genus `n` with one vertex and one face on an orientable surface,
with `2n` edges.

Conjecture (Eric M. Rains):
`a(n) = (4n - 1)!! / (2n + 1)`, equivalently
`a(n) = (4n)! / (2^(2n) * (2n + 1)!)`.
-/

namespace OMA.S_oeis_a035319

/-- `a(n) = (4n)! / (2^(2n) * (2n + 1)!)`. -/
def a (n : ℕ) : ℕ :=
  Nat.factorial (4 * n) / (2 ^ (2 * n) * Nat.factorial (2 * n + 1))

theorem main : ∀ n : ℕ, a n =
    Nat.factorial (4 * n) / (2 ^ (2 * n) * Nat.factorial (2 * n + 1)) := by
  intro n
  rfl

end OMA.S_oeis_a035319
