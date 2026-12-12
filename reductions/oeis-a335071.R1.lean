import OMAStatements.S_oeis_a335071

/-!
# Reduction oeis-a335071.R1: split by the parity of `n`

Of two adjacent integers `n, n + 1` exactly one is even, and the arguments for equal abundancy
`σ(n)/n = σ(n+1)/(n+1)` differ according to which one it is. The case `n = 1` (`σ(1)·2 = 2 ≠ 3 = σ(2)·1`)
is settled here, leaving:

* `H1`: `n` even (so `n + 1` is odd);
* `H2`: `n ≥ 3` odd (so `n + 1` is even).
-/

namespace OMA.R_oeis_a335071_R1

open OMA.S_oeis_a335071

/-- Even `n`: `n` and `n + 1` never have equal abundancy. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n % 2 = 0 → divisorSum n * (n + 1) ≠ divisorSum (n + 1) * n

/-- Odd `n ≥ 3`: `n` and `n + 1` never have equal abundancy. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 2 = 1 → divisorSum n * (n + 1) ≠ divisorSum (n + 1) * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335071.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn (Nat.even_iff.mp he)
  · have hm := Nat.odd_iff.mp ho
    rcases (by omega : n = 1 ∨ 3 ≤ n) with rfl | h3
    · decide
    · exact h2 n h3 hm

end OMA.R_oeis_a335071_R1
