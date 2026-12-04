import Mathlib

/-!
# A392406: Maximum number of runs-resistance extensions of an integer sequence

Source: https://oeis.org/A392406
Credit: @bufoproover

Start with any nonempty list of `n` integers. The run-length map replaces the
list by the lengths of its maximal consecutive runs of equal entries, in order.
The runs-resistance is the least number of applications of this map needed to
reach a singleton, so a singleton has runs-resistance zero. Each extension
appends the runs-resistance of the entire current list, including all previous
extensions.

Number the terms of the evolving sequence from one. For `m ≥ n`, let `s_m`
be the prefix of length `m`, obtained after `m - n` extensions. The stopping
criterion is that `m > 1`, the next term equals the last term of `s_m`, and the
run-length list of `s_m` either has exactly one entry or has final two entries
`a, b` with `a < b`. The equality printed in the entry is read as an equality
of consecutive terms of the evolving sequence, not of consecutive catalogued
maxima.

The conjecture is that every nonempty integer seed reaches a prefix satisfying
this criterion, with no additional stopping rule needed. The entry gives the
absence of cycles of period greater than one as a consequence.
-/

namespace OMA.S_oeis_a392406

def runLengths (xs : List ℤ) : List ℤ :=
  (List.splitBy (fun x y => x == y) xs).map (fun run => Int.ofNat run.length)

noncomputable def runsResistance (xs : List ℤ) : ℕ :=
  sInf {k : ℕ | (Nat.iterate runLengths k xs).length = 1}

noncomputable def extend (xs : List ℤ) : List ℤ :=
  xs ++ [Int.ofNat (runsResistance xs)]

theorem main : ∀ seed : List ℤ, seed ≠ [] →
    ∃ m : ℕ, seed.length ≤ m ∧ 1 < m ∧
      let current := Nat.iterate extend (m - seed.length) seed
      let lengths := runLengths current
      current.getLast? = some (Int.ofNat (runsResistance current)) ∧
        (lengths.length = 1 ∨ ∃ a b : ℤ, a < b ∧ List.IsSuffix [a, b] lengths) := by
  sorry

end OMA.S_oeis_a392406
