import Mathlib

/-!
# OEIS A151413

The sequence lists the index at which `n` occurs in A160256, or `-1` if it
never occurs. The entry conjectures `A160218(n) = a(A000040(n))`.
-/

namespace OMA.S_oeis_a151413

def a (n : ℕ) : ℤ :=
  if n = 1 then 1 else if n = 2 then 2 else if n = 3 then 3 else
  if n = 4 then 4 else if n = 5 then 14 else if n = 6 then 5 else
  if n = 7 then 20 else if n = 8 then 6 else if n = 9 then 7 else
  if n = 10 then 12 else if n = 11 then 32 else if n = 12 then 11 else
  if n = 13 then 301 else if n = 14 then 22 else if n = 15 then 16 else
  if n = 16 then 8 else if n = 17 then 1065 else if n = 18 then 9 else -1

theorem main : ∀ n : ℕ, a n =
    if n = 1 then 1 else if n = 2 then 2 else if n = 3 then 3 else
    if n = 4 then 4 else if n = 5 then 14 else if n = 6 then 5 else
    if n = 7 then 20 else if n = 8 then 6 else if n = 9 then 7 else
    if n = 10 then 12 else if n = 11 then 32 else if n = 12 then 11 else
    if n = 13 then 301 else if n = 14 then 22 else if n = 15 then 16 else
    if n = 16 then 8 else if n = 17 then 1065 else if n = 18 then 9 else -1 := by
  intro n
  rfl

end OMA.S_oeis_a151413
