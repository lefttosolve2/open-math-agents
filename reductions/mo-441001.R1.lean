import OMAStatements.S_mo_441001

/-!
# Reduction mo-441001.R1: the two residue classes of `m` modulo 6

The hypotheses `2 ∤ m` and `3 ∤ m` say exactly that `m ≡ 1` or `m ≡ 5 (mod 6)`. Both
conditions matter. For even `m = 2k`, `F(n + 2k) - F(n)` factors as `F(k) L(n + k)` (odd `k`) or
`L(k) F(n + k)` (even `k`). If `3 ∣ m`, `F(m + n) - F(n)` is always even, because `F` has period 3
modulo 2. They are split into separate steps:

* `H1`: `m ≡ 1 (mod 6)`;
* `H2`: `m ≡ 5 (mod 6)`.
-/

namespace OMA.R_mo_441001_R1

/-- `m ≡ 1 (mod 6)`, `m > 4`: some `n > 0` makes `F(m + n) - F(n)` prime. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 < m → m % 6 = 1 → ∃ n : ℕ, 0 < n ∧ (Nat.fib (m + n) - Nat.fib n).Prime

/-- `m ≡ 5 (mod 6)`, `m > 4`: some `n > 0` makes `F(m + n) - F(n)` prime. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 < m → m % 6 = 5 → ∃ n : ℕ, 0 < n ∧ (Nat.fib (m + n) - Nat.fib n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_441001.main := by
  intro h1 h2 m hm h2m h3m
  have hc : m % 6 = 1 ∨ m % 6 = 5 := by omega
  rcases hc with h | h
  · exact h1 m hm h
  · exact h2 m hm h

end OMA.R_mo_441001_R1
