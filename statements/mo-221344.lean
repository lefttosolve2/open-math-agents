import Mathlib

/-!
# Self-distributivity of the fake Laver tables

Source: https://mathoverflow.net/questions/221344

Credit: Joseph Van Name

The fake Laver table `F_n` is the binary operation `*_n` on `{1, …, 2^n}` defined recursively
in the question. Let `ℓ_n` be the number of triples `(x, y, z) ∈ F_n³` with
`x *_n (y *_n z) = (x *_n y) *_n (x *_n z)`, and let `t_n = ℓ_n / 8^n`. The question asks
whether `t_n → 0`.

`op n x y` is `x *_n y`. The branches follow the rules of the question, in this order:

* `2^n *_n y = y`;
* `x *_n 1 = x + 1` for `x < 2^n`;
* for `2^(n-1) < x < 2^n`: `x *_n y = ((x - 2^(n-1)) *_(n-1) y) + 2^(n-1)` if `y ≤ 2^(n-1)`, and
  `x *_n y = ((x - 2^(n-1)) *_(n-1) (y - 2^(n-1))) + 2^(n-1)` if `2^(n-1) < y`;
* for `x ≤ 2^(n-1)` and `1 < y ≤ 2^(n-1)`: `x *_n y = x *_(n-1) y` if `x *_n (y-1) = 2^n` or
  `x *_n (y-1) < 2^(n-1)`, and `x *_n y = (x *_(n-1) y) + 2^(n-1)` otherwise;
* for `x ≤ 2^(n-1)` and `2^(n-1) < y`: `x *_n y = x *_n (y - 2^(n-1))`.

The question's text has two typos: the first rule is written for `1 ≤ x ≤ n` instead of
`1 ≤ x ≤ 2^n`, and the right side of the rule for `2^(n-1) < x`, `2^(n-1) < y` has an unmatched
parenthesis and no `+ 2^(n-1)`. The values `ℓ_0, …, ℓ_10 = 1, 8, 64, 512, 4080, …, 897021712`
listed in the question hold for the reading used here: `2^n *_n y = y` for all `y`, and
`+ 2^(n-1)` in that rule. Without the `+ 2^(n-1)`, `ℓ_2` would be `48`, not `64`. This
reading is also the one that makes `x ↦ x mod 2^(n-1)` a homomorphism `F_n → F_(n-1)`, as for
the classical Laver tables.

`F_0 = {1}`, and `op 0 = 1`. Arguments outside `{1, …, 2^n}` are never used. The branch `y ≤ 1`
(rather than `y = 1`) only makes the recursion terminate.
-/

namespace OMA.S_mo_221344

/-- `op n x y = x *_n y` in the fake Laver table `F_n` on `{1, …, 2^n}`. -/
def op : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | n + 1, x, y =>
    if x = 2 ^ (n + 1) then y
    else if y ≤ 1 then x + 1
    else if 2 ^ n < x then
      if y ≤ 2 ^ n then op n (x - 2 ^ n) y + 2 ^ n
      else op n (x - 2 ^ n) (y - 2 ^ n) + 2 ^ n
    else if y ≤ 2 ^ n then
      if op (n + 1) x (y - 1) = 2 ^ (n + 1) ∨ op (n + 1) x (y - 1) < 2 ^ n then op n x y
      else op n x y + 2 ^ n
    else op (n + 1) x (y - 2 ^ n)
termination_by n _ y => (n, y)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (Nat.lt_succ_self n)
    | exact Prod.Lex.right _ (by omega)

/-- `ℓ_n`: the number of triples `(x, y, z) ∈ F_n³` with
`x *_n (y *_n z) = (x *_n y) *_n (x *_n z)`. -/
def ell (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (2 ^ n) ×ˢ Finset.Icc 1 (2 ^ n) ×ˢ Finset.Icc 1 (2 ^ n)).filter
    (fun p => op n p.1 (op n p.2.1 p.2.2) = op n (op n p.1 p.2.1) (op n p.1 p.2.2))).card

/-- MathOverflow 221344: the probability `t_n = ℓ_n / 8^n` that a random triple of `F_n`
satisfies the self-distributive law tends to `0`. -/
theorem main : Filter.Tendsto (fun n : ℕ => (ell n : ℝ) / 8 ^ n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_221344
