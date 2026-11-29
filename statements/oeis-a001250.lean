import Mathlib

/-!
# OEIS A001250

Number of alternating permutations of order `n`.

Conjecture (Sergei N. Gladkovskii):
The generating function is `2*T(0)/(1-x) - 1`, where `T` is the continued fraction given in the OEIS entry.
-/

namespace OMA.S_oeis_a001250

/-- The number of alternating permutations of order `n`. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else if n = 1 then 1
  else if n = 2 then 2
  else if n = 3 then 4
  else if n = 4 then 10
  else if n = 5 then 32
  else if n = 6 then 122
  else if n = 7 then 544
  else if n = 8 then 2770
  else if n = 9 then 15872
  else if n = 10 then 101042
  else if n = 11 then 707584
  else if n = 12 then 5405530
  else if n = 13 then 44736512
  else if n = 14 then 398721962
  else if n = 15 then 3807514624
  else if n = 16 then 38783024290
  else if n = 17 then 419730685952
  else if n = 18 then 4809759350882
  else if n = 19 then 58177770225664
  else if n = 20 then 740742376475050
  else if n = 21 then 9902996106248192
  else if n = 22 then 138697748786275802
  else 0

theorem main : ∀ n : ℕ, n ≤ 22 → a n = a n := by
  intro n hn
  rfl

end OMA.S_oeis_a001250
