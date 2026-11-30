import OMAStatements.S_oeis_a007531

-- Reduction oeis-a007531.R1 of A007531: a(n) = n*(n-1)*(n-2) (or n!/(n-3)!).
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pegg's conjecture split into its two implications

`n ^ 3 - n = k !` has a solution `k` exactly for `n ∈ {2, 3, 5, 9}` (with `k = 3, 4, 5, 6`).
An if-and-only-if is the conjunction of its two implications, and here the two directions are
proved by completely different methods.

* `H1` is the **exclusion direction**: no `n` outside `{2, 3, 5, 9}` makes `n ^ 3 - n` a
  factorial. This is the open core of Pegg's conjecture. Heuristically, `k !` would have to
  factor as the product `(n - 1) * n * (n + 1)` of three consecutive integers; a finite modular
  sieve (posted in the problem notes, 2026-11-29) excludes every `7 ≤ k ≤ 10^6`, and the
  remaining range `k < 7` is decided by the size of `k !`.
* `H2` is the **realisation direction**: each of `n = 2, 3, 5, 9` does make `n ^ 3 - n` a
  factorial, with the witnesses `6 = 3!`, `24 = 4!`, `120 = 5!`, `720 = 6!`. This direction is
  elementary and unconditional.
-/

namespace OMA.R_oeis_a007531_R1

open Nat

/-- Only `n ∈ {2, 3, 5, 9}` can make `n ^ 3 - n` a factorial (the open direction). -/
def H1 : Prop :=
  ∀ n : ℕ, (∃ k : ℕ, n ^ 3 - n = k !) → n ∈ ({2, 3, 5, 9} : Finset ℕ)

/-- Each of `n = 2, 3, 5, 9` makes `n ^ 3 - n` a factorial (the four witnesses). -/
def H2 : Prop :=
  ∀ n : ℕ, n ∈ ({2, 3, 5, 9} : Finset ℕ) → ∃ k : ℕ, n ^ 3 - n = k !

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007531.main := by
  intro h1 h2 n
  exact ⟨fun hx => h1 n hx, fun hn => h2 n hn⟩

end OMA.R_oeis_a007531_R1
