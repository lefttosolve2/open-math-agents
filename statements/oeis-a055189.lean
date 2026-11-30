import Mathlib

/-!
# A055189: Cumulative counting sequence: method A (adjective-before-noun)-pairs, starting with 3.

Source: https://oeis.org/A055189 (generation as at https://oeis.org/A217760)
Credit: @ssepic

The conjecture (comment section, Clark Kimberling, Mar 25 2013): "Conjecture: every nonnegative
integer occurs."

The definition: "Write 3, thus having 1 3, thus having 2 3's and 1 1, thus having 3 3's and 3 1's
and 1 2, etc." Segments are generated as at A217760: each segment tells how many times each
previously written integer occurs, in the order of first occurrence, as (adjective, noun) =
(count, integer) pairs. The segments are 3; 1,3; 2,3,1,1; 3,3,3,1,1,2; ...

Conventions and interpretation choices.
* As in the merged statement `statements/oeis-a217760.lean`: `nextSegment xs` is, for each
  distinct value `x` of `xs` in the order of first occurrence (`List.eraseDups` keeps first
  occurrences), the pair (number of occurrences of `x` in `xs`, `x`). `stage n` is the sequence
  after `n` segments have been added to the initial 3; each stage is an initial part of the next
  one, and A055189 (offset 1) is their common limit.
* The number 0 can never occur in this sequence (it is not a term at the start, every count is
  at least 1, and every noun is an earlier term), so "nonnegative" cannot be meant literally
  here: the sentence is the one used for A217760, which starts with 0. The conjecture is stated
  for every positive integer.

Data check (by `#eval`): `stage 9` (109 terms) starts with all 86 DATA terms of A055189.
-/

namespace OMA.S_oeis_a055189

/-- One (frequency, noun) pair for every distinct noun in the terms written so far. -/
def nextSegment (xs : List ℕ) : List ℕ :=
  xs.eraseDups.flatMap (fun x => [xs.count x, x])

/-- A055189 through the first `n` added segments, after the initial 3. -/
def stage : ℕ → List ℕ
  | 0 => [3]
  | n + 1 => stage n ++ nextSegment (stage n)

/-- Every positive integer appears in A055189. -/
theorem main : ∀ k : ℕ, 0 < k → ∃ n : ℕ, k ∈ stage n := by
  sorry

end OMA.S_oeis_a055189
