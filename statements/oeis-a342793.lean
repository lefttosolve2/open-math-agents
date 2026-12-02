import Mathlib

namespace OMA.S_oeis_a342793

/-- Index zero adjoins the empty word. Multiples of three have initial
digit one, and the other indices have initial digit zero. The recursive
index is the number of earlier positions of the same kind. -/
def word (n : ℕ) : List Bool :=
  if h : n = 0 then []
  else if n % 3 = 0 then true :: word (n/3-1)
  else false :: word (n-n/3-1)
termination_by n
decreasing_by
  all_goals omega

/-- The position of a word in the induced ordering of A342753. -/
def position : List Bool → ℕ
  | [] => 0
  | false :: w => position w + position w / 2 + 1
  | true :: w => 3 * (position w + 1)

def readLow : List Bool → ℕ
  | [] => 0
  | b :: w => 2 * readLow w + b.toNat

/-- The position of the standard binary expansion divided by three. -/
def a342793 (n : ℕ) : ℕ := position n.bits.reverse / 3

/-- Read the binary numeral at the nth position starting with a one. -/
def a342794 (n : ℕ) : ℕ := readLow (word (3*n)).reverse

theorem main : (∀ n, 0 < n → 0 < a342793 n ∧ a342794 (a342793 n) = n) ∧
    (∀ n, 0 < n → 0 < a342794 n ∧ a342793 (a342794 n) = n) := by
  sorry

end OMA.S_oeis_a342793
