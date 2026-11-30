import Mathlib

/-!
# A359008: Jane Street's infinite sidewalk's greedy walk inverse mapping.

Source: https://oeis.org/A359008
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a359008

/-- Forward jump from slab `n`. -/
def fwd (n : ℕ) : ℕ :=
  n + n / 2 + 1

/-- Backward jump from slab `n`. -/
def bwd (n : ℕ) : ℕ :=
  n - n / 2 - 1

/-- The slabs visited after `n` jumps, most recent first. -/
def walk : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let L := walk n
    let x := L.headD 0
    (if 1 ≤ x ∧ bwd x ∉ L then bwd x else fwd x) :: L

/-- The slab reached after `n` jumps (A359005 with offset zero). -/
def a (n : ℕ) : ℕ :=
  (walk n).headD 0

/--
A359008: it is conjectured that every nonnegative integer occurs in the greedy
walk, so the inverse mapping exists for every nonnegative integer.
-/
theorem main : ∀ m : ℕ, ∃ n : ℕ, a n = m := by
  sorry

end OMA.S_oeis_a359008

