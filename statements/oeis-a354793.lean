import Mathlib

namespace OMA.S_oeis_a354793

/-- Insert the binary digits of `rank` into the zero positions of `mask`.
In increasing rank order this enumerates numbers disjoint from the mask. -/
def deposit : ℕ → ℕ → ℕ → ℕ
  | 0, _, rank => rank
  | fuel + 1, mask, rank =>
    if rank = 0 then 0 else
      if mask % 2 = 0 then rank % 2 + 2 * deposit fuel (mask / 2) (rank / 2)
      else 2 * deposit fuel (mask / 2) rank

def reverseTerms : ℕ → List ℕ
  | 0 => [2, 1, 0]
  | t + 1 =>
    let old := reverseTerms t
    let mask := (old.take ((t + 3) / 2)).sum
    let candidate := fun k => deposit (mask.log2 + 1) mask k
    let rank := (List.range (old.length + 1)).find? fun k => !(old.contains (candidate k))
    candidate (rank.getD 0) :: old

def weight : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | t + 3 =>
    let mask := ((reverseTerms t).take ((t + 3) / 2)).sum
    ((List.range mask.log2).filter fun j => !(mask.testBit j)).length

def ordinary : List ℕ := [3, 1, 2, 0, 1, 1, 3, 1, 2, 0, 2, 2]

def exceptional : List ℕ := [3, 1, 3, 1, 2, 0, 1, 1, 2, 0, 2, 2]

/-- Block sizes in the published encoding, beginning with `79`.
A block starts with `79` followed by the listed repetitions of `6264`. -/
def repetitions (b : ℕ) : ℕ := 2^((b + 1) / 2 + if 5 ≤ b then 1 else 0) - 1

def encodedBlocks : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, b, i =>
    if i = 0 then exceptional else
      if i ≤ repetitions b then ordinary else
        encodedBlocks fuel (b + 1) (i - repetitions b - 1)

def exceptionIndex (j : ℕ) : ℕ :=
  (if j % 2 = 0 then 9 * 2^(j / 2) else 3 * 2^(j / 2 + 2)) - 7

noncomputable def expectedPeriod (n : ℕ) : List ℕ := by
  classical
  exact if n ∈ Set.range exceptionIndex then exceptional else ordinary

theorem main :
    (∀ n : ℕ, 0 < n →
      weight n = if n ≤ 28 then
        ([0,0,1,1,2,0,1,1,2,0,2,2,3,1,2,0,1,1,3,1,2,0,1,1,2,0,2,2] :
          List ℕ)[n - 1]?.getD 0
      else
        (encodedBlocks ((n - 29) / 12 + 1) 0 ((n - 29) / 12))[(n - 29) % 12]?.getD 0) ∧
    (∀ n : ℕ, 28 < n → n % 12 = 5 →
      (List.range 12).map (fun i => weight (n + i)) =
        expectedPeriod n) := by
  sorry

end OMA.S_oeis_a354793
