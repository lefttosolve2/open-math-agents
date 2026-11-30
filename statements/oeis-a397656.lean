import Mathlib

/-!
# A397656: a(n) is the smallest k such that A397224(k) = n or -1 if no such k exists.

Source: https://oeis.org/A397656
Credit: @mwhuss

Conjecture (desk statement): "k will always exist", i.e. A397224 is surjective on ℕ.

A397224 (inlined, self-contained): the number of ORDERED pairs (i, j) of positive
naturals with i * j = m and |i - j| a perfect square. `Nat.divisorsAntidiagonal m`
lists all ordered factor pairs (i, j) with i * j = m, counting (i, j) and (j, i)
separately and (d, d) once — matching OEIS a(36) = 5 via
(18,2), (2,18), (6,6), (12,3), (3,12).
-/

namespace OMA.S_oeis_a397656

/-- Absolute difference of two naturals as a natural. -/
def adiff (i j : ℕ) : ℕ := Int.natAbs ((i : ℤ) - (j : ℤ))

/-- A397224: number of ordered pairs `(i, j)` of positive naturals with `i * j = m`
and `|i - j|` a perfect square. -/
noncomputable def a (m : ℕ) : ℕ :=
  by
    classical
    exact ((Nat.divisorsAntidiagonal m).filter
      (fun p => ∃ t : ℕ, adiff p.1 p.2 = t * t)).card

theorem main : ∀ n : ℕ, ∃ k : ℕ, a k = n := by
  sorry

end OMA.S_oeis_a397656
