import Mathlib

/-!
# OEIS A130287: difference of two descending dungeons, A121296(n) - A121263(n)

Source: https://oeis.org/A130287
Credit: Sudharsan Rajendiran

A130287(n) = A121296(n) - A121263(n) (offset 10). Here `N_b` means: take the decimal expansion of
`N` and evaluate it as if it were a base-`b` expansion. A121263(n) is the dungeon
`10_(11_(12_(..._((n-1)_n))))` with the subscripts evaluated from the bottom upwards, and A121296(n)
is `((n_(n-1))_(n-2))..._10`, read from the top downwards. The entry conjectures that all terms
are `≥ 0`. We state: for every `n ≥ 10`, `A121263(n) ≤ A121296(n)`.

Conventions: `N_b` is `Nat.ofDigits b (Nat.digits 10 N)`; `List.range' 10 (n - 10)` is the list
`10, 11, ..., n - 1`. The nonnegativity of the integer difference is stated as `≤` between the two
natural numbers.
-/

namespace OMA.S_oeis_a130287

/-- `N_b`: the decimal expansion of `N` read in base `b`. -/
def sub (N b : ℕ) : ℕ :=
  Nat.ofDigits b (Nat.digits 10 N)

/-- A121263(n) = `10_(11_(..._((n-1)_n)))` for `n ≥ 10`. -/
def alpha (n : ℕ) : ℕ :=
  (List.range' 10 (n - 10)).foldr (fun i b => sub i b) n

/-- A121296(n) = `((n_(n-1))_(n-2))..._10` for `n ≥ 10`. -/
def delta (n : ℕ) : ℕ :=
  (List.range' 10 (n - 10)).foldr (fun b t => sub t b) n

theorem main : ∀ n : ℕ, 10 ≤ n → alpha n ≤ delta n := by
  sorry

end OMA.S_oeis_a130287
