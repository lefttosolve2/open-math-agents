import OMAStatements.S_oeis_a033212

/-!
# Disproof of `OMA.S_oeis_a033212.main`

The third conjunct of the statement says that every prime `p` with
`p % 30 = 1` or `19` is of the form `x^2 + x*y + 19*y^2` with `x, y : ℕ`.
The prime `p = 919` is a counterexample: `919 % 30 = 19`, but
`x^2 + x*y + 19*y^2 = 919` has no solution in nonnegative integers.
(The integer solutions are `(4,-7), (-3,7), (3,-7), (-4,7)`.)
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a033212.main) := by
  intro h
  have hp : Nat.Prime 919 := by norm_num
  have hmod : 919 % 30 = 1 ∨ 919 % 30 = 19 := by norm_num
  have h2 : ∃ x y : ℕ, 919 = x ^ 2 + x * y + 19 * y ^ 2 :=
    (h 919 hp).2.2.1 |>.1 hmod
  rcases h2 with ⟨x, y, hxy⟩
  have hx2 : x ^ 2 ≤ 919 := by nlinarith [Nat.zero_le (x * y), Nat.zero_le (19 * y ^ 2)]
  have hy2 : 19 * y ^ 2 ≤ 919 := by nlinarith [Nat.zero_le (x ^ 2), Nat.zero_le (x * y)]
  have hx : x ≤ 30 := by nlinarith
  have hy : y ≤ 6 := by nlinarith
  interval_cases x <;> interval_cases y <;> norm_num at hxy
