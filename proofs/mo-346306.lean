import OMAStatements.S_mo_346306

/-!
Proof of the product formula for the shifted partial-sum operator
`C a f n = (∑ i < n, f i) + a * f n`.

We argue by induction on `n`. For `n = 0` both sides equal `a ^ 2 * f 0 * g 0`.
For the step, `C a f (n+1) = C a f n + (1 - a) * f n + a * f (n+1)`, and expanding the
partial sum of the summand `h i = f i * C a g i + C a f i * g i - (2a-1) f i g i` by one
term reduces the claim to the induction hypothesis plus a polynomial identity, closed by
`linear_combination`.
-/

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_346306.main := by
  intro R _ a f g n
  induction n with
  | zero =>
    simp only [OMA.S_mo_346306.C, Finset.range_zero, Finset.sum_empty]
    ring
  | succ n ih =>
    simp only [OMA.S_mo_346306.C, Finset.sum_range_succ] at ih ⊢
    linear_combination ih
