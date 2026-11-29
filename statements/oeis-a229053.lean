import Mathlib

/-!
# A229053: Number of standard Young tableaux of n cells and height <= 11

Source: https://oeis.org/A229053
Credit: @Jakeybakeypants

`a(n)` is the number of standard Young tableaux with `n` cells and at most
`11` rows (1, 1, 2, 4, 10, 26, 76, 232, 764, 2620, 9496, ...).  Equivalently
(the standard bijection, recorded in the OEIS entries of this family),
`a(n)` is the number of words `w` of length `n` over the alphabet
`{a_1, ..., a_11}` such that every prefix `z` of `w` satisfies
`#(z, a_1) >= #(z, a_2) >= ... >= #(z, a_11)`; this description is used as
the definition below (the letter of position `t` is the row of the cell
containing `t`).

Conjecture (Vaclav Kotesovec, in the OEIS entry): for tableaux with height
`<= k`, `a(n) ~ k^n/Pi^(k/2) * (k/n)^(k*(k-1)/4) * Product_{j=1..k} Gamma(j/2)`;
set `k = 11` for this sequence.

The asymptotic equivalence is stated as: the ratio of `a(n)` to the right
hand side tends to `1` as `n` tends to infinity.
-/

namespace OMA.S_oeis_a229053

open Filter

/-- The number of words of length `n` over `Fin 11` in which, for every
prefix, the count of letter `j` is at most the count of letter `i`
whenever `i ≤ j`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {w : Fin n → Fin 11 | ∀ m ≤ n, ∀ i j : Fin 11, i ≤ j →
    (Finset.univ.filter (fun t : Fin n => t.val < m ∧ w t = j)).card ≤
    (Finset.univ.filter (fun t : Fin n => t.val < m ∧ w t = i)).card}

/-- Kotesovec's conjecture with `k = 11`. -/
theorem main :
    Tendsto
      (fun n : ℕ => (a n : ℝ) /
        ((11 : ℝ) ^ n / Real.pi ^ ((11 : ℝ) / 2) *
          ((11 : ℝ) / (n : ℝ)) ^ ((11 : ℝ) * (11 - 1) / 4) *
          ∏ j ∈ Finset.Icc (1 : ℕ) 11, Real.Gamma ((j : ℝ) / 2)))
      atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a229053
