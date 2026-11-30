import Mathlib

/-!
# A048669: The Jacobsthal function g(n): maximal gap in a list of all the integers relatively prime to n.

Source: https://oeis.org/A048669
Credit: @<your GitHub handle>

The Jacobsthal function `g(n)` is the maximal gap between consecutive integers
coprime to `n`; equivalently, the least `m` such that among any `m` consecutive
integers `i, i+1, ..., i+m-1` there is at least one relatively prime to `n`.
The definition refers to all integers, not just those in `1..n-1`.

Jacobsthal (1960) conjectured that `g(n) = O((log n / log log n)^2)`.  Iwaniec
proved the weaker bound `g(n) = O(log^2 n)`; the conjectured sharper bound remains
open. (OEIS wiki "Jacobsthal function"; standard statement as in Yazdi,
arXiv:1801.01754.)
-/

namespace OMA.S_oeis_a048669

open Filter

/-- Jacobsthal function `g(n)` (A048669): the least `m` such that every `m`
consecutive integers contain one coprime to `n`. -/
noncomputable def g (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ s : ℤ, ∃ i ∈ Finset.range m, IsCoprime (s + i) (n : ℤ)}

/-- Jacobsthal's conjecture: `g(n) = O((log n / log log n)^2)`. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (g n : ℝ) ≤ C * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ 2 := by
  sorry

end OMA.S_oeis_a048669