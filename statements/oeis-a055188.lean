import Mathlib

/-!
# A055188: Cumulative counting sequence: method A (adjective-before-noun) pairs, starting with 2.

Source: https://oeis.org/A055188
Credit: @g-wimmer

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a055188

/-! Method A (adjective-before-noun), as in the example of A217760 and the Mathematica code of
A055188 (`s = {2}; s = Flatten[{s, {Count[s, #], #} & /@ DeleteDuplicates[s]}]`): a segment tells
how many times each previously written integer occurs, in the order of first occurrence, each
record written as the pair (count, integer). `step` appends that record to the segment written so
far; `seg k` is the k-th segment, so `seg k` is a prefix of `seg (k+1)`, and the sequence is the
limit of these segments. -/

def firstOrder (s : List ℕ) : List ℕ := (s.reverse.eraseDups).reverse

def step (s : List ℕ) : List ℕ := s ++ ((firstOrder s).map (fun x => [s.count x, x])).flatten

def seg : ℕ → List ℕ
  | 0 => [2]
  | n + 1 => step (seg n)

/-- Kimberling's conjecture (Mar 25 2013): every nonnegative integer occurs in the sequence,
i.e. in some segment. -/
theorem main : ∀ m : ℕ, ∃ k : ℕ, m ∈ seg k := by
  sorry

end OMA.S_oeis_a055188

