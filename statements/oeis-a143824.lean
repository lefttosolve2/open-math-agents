import Mathlib

/-!
# A143824: Size of the largest subset {x(1),x(2),...,x(k)} of {1,2,...,n} with the property that all differences |x(i)-x(j)| are distinct.

Source: https://oeis.org/A143824
Credit: @ssepic

The conjecture (formula section, Sayan Dutta, Aug 29 2024): "It is conjectured by Erdos
(for $500) that a(n) < n^(1/2) + o(n^e) for all e>0."

A set has all differences `|x(i) - x(j)|` (over pairs `i ≠ j`) distinct exactly when any two
pairs `b < a` and `d < c` from the set with `a - b = c - d` are the same pair; this is the
condition used below (the subtractions are of a smaller number from a larger one, so no
truncation happens). `a n` is the largest size of such a subset of `{1, ..., n}`, the offset
of the sequence being `0` (`a 0 = 0`).

"a(n) < n^(1/2) + o(n^e)" is read as: there is a function `g` with `g(n) = o(n^e)` and
`a(n) < n^(1/2) + g(n)` for every `n`. (Asking it only for all large `n` is equivalent, since
changing `g` at finitely many `n` keeps it `o(n^e)`.)
-/

namespace OMA.S_oeis_a143824

open Filter Asymptotics

/-- The largest size of a subset of `{1, ..., n}` all of whose pairwise differences are
distinct (a Sidon set). -/
def a (n : ℕ) : ℕ :=
  (((Finset.Icc 1 n).powerset).filter (fun S : Finset ℕ =>
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, y < x → w < z → x - y = z - w →
        x = z ∧ y = w)).sup Finset.card

/-- Erdős's conjecture as stated in OEIS A143824: for every `e > 0`,
`a(n) < n^(1/2) + o(n^e)`. -/
theorem main : ∀ e : ℝ, 0 < e →
    ∃ g : ℕ → ℝ, (g =o[atTop] fun n : ℕ => (n : ℝ) ^ e) ∧
      ∀ n : ℕ, (a n : ℝ) < Real.sqrt n + g n := by
  sorry

end OMA.S_oeis_a143824
