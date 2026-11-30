import OMAStatements.S_mo_450771

/-!
# `n! + 1` triangular: split at `n = 15`

`n! + 1 = k(k+1)/2` is equivalent to `8 n! + 9 = (2k+1)^2`, since `k(k+1)` is even.

* `H1`: the open range `n ≥ 15`, stated as `8 n! + 9` is not an odd square.
* `H2`: the finite check `n < 15` (only `n = 2`, `k = 2` works), together with the
  conversion of the triangular equation into the odd-square equation.
-/

namespace OMA.R_mo_450771_R1

/-- The open range: for `n ≥ 15`, `8 n! + 9` is not an odd square. -/
def H1 : Prop := ∀ n k : ℕ, 15 ≤ n → 8 * n.factorial + 9 ≠ (2 * k + 1) ^ 2

/-- The finite range `n < 15`, and the triangular equation rewritten as an odd square. -/
def H2 : Prop := (∀ n k : ℕ, n < 15 → n.factorial + 1 = k * (k + 1) / 2 → n.factorial + 1 = 3) ∧ (∀ n k : ℕ, n.factorial + 1 = k * (k + 1) / 2 → 8 * n.factorial + 9 = (2 * k + 1) ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_450771.main := by
  intro h1 h2 n k h
  rcases Nat.lt_or_ge n 15 with hn | hn
  · exact h2.1 n k hn h
  · exact absurd (h2.2 n k h) (h1 n k hn)

end OMA.R_mo_450771_R1
