import Mathlib

/-!
# A359008: Jane Street's infinite sidewalk's greedy walk inverse mapping.

Source: https://oeis.org/A359008
Credit: @bufoproover

The slabs are numbered by the nonnegative integers. Slab `s` has label
`⌊s / 2⌋ + 1`, so the labels are `1, 1, 2, 2, 3, 3, …`. At time `0` the
walk is on slab `0`, which already counts as visited. Each jump advances
time by one. From a slab with label `k`, jump backward by `k` if the
destination is nonnegative and unvisited. Otherwise jump forward by `k`
if that destination is unvisited. No slab may be visited twice. If neither
jump is legal, no slab is recorded at the next or any later time. The slab
at time `i` is the term `A359005(i)`. ([oeis.org](https://oeis.org/A359005))

For each nonnegative integer `n`, the term `a(n)` of A359008 is the least
nonnegative time `i` at which the walk visits slab `n`, if there is such
a time. The conjecture is that `a(n)` exists for every nonnegative `n`.
OEIS reports a computer check for all `0 ≤ n < 7884654`. If the conjecture
holds, `a` is a bijection from the nonnegative integers to themselves. ([oeis.org](https://oeis.org/A359008))
-/

namespace OMA.S_oeis_a359008

def walk : ℕ → Option (ℕ × Finset ℕ)
  | 0 => some (0, {0})
  | t + 1 =>
    match walk t with
    | none => none
    | some (s, visited) =>
      let k := Nat.div s 2 + 1
      if k ≤ s ∧ s - k ∉ visited then
        some (s - k, insert (s - k) visited)
      else if s + k ∉ visited then
        some (s + k, insert (s + k) visited)
      else
        none

theorem main :
    ∀ n : ℕ, ∃ i : ℕ, IsLeast {t : ℕ | (walk t).map Prod.fst = some n} i := by
  sorry

end OMA.S_oeis_a359008
