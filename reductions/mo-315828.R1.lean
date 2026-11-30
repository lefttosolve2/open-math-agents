import OMAStatements.S_mo_315828

/-!
# Splitting by the size of `n`

* `H1`: the range `n ≥ 8`, the real content of the question.
* `H2`: the finitely many cases `n < 8`, where `p(n)` is one of `1, 1, 2, 3, 5, 7, 11, 15`;
  none of these is a perfect power `b ^ e` with `b, e ≥ 2` (those up to `15` are `4, 8, 9`).
-/

namespace OMA.R_mo_315828_R1

/-- The range `n ≥ 8`. -/
def H1 : Prop :=
  ∀ n b e : ℕ, 8 ≤ n → 2 ≤ b → 2 ≤ e → Fintype.card (Nat.Partition n) ≠ b ^ e

/-- The finitely many cases `n < 8`. -/
def H2 : Prop :=
  ∀ n b e : ℕ, n < 8 → 2 ≤ b → 2 ≤ e → Fintype.card (Nat.Partition n) ≠ b ^ e

theorem main : H1 → H2 → type_of% @OMA.S_mo_315828.main :=
  fun h1 h2 n b e hb he => (Nat.lt_or_ge n 8).elim (h2 n b e · hb he) (h1 n b e · hb he)

end OMA.R_mo_315828_R1
