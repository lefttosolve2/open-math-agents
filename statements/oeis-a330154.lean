import Mathlib

/-!
# A330154: Each term is visited by moving left if it is prime and right otherwise

Source: https://oeis.org/A330154
Credit: @bufoproover

Indices and values are positive integers, and the starting index is 1.
Assign the terms in increasing order of index. At index `n`, choose the least
unused positive value `v` whose jump is admissible. The jump lands at `n - v`
if `v` is prime and at `n + v` otherwise, so a value of 1 gives a rightward
jump. Compute the destination in the integers. Reject the jump if it lands
at a nonpositive index, lands at index 1, lands at an index that already has
a predecessor, or closes a loop with the jumps assigned so far.

The sequence is conjectured to be a permutation of the positive integers.
Since the construction makes the values distinct, this asks whether every
positive value occurs. Separately, every index greater than 1 is conjectured
to have a predecessor, meaning a positive index whose jump lands there.
The reported roughly linear growth of the least missing value and the least
index greater than 1 still lacking a predecessor motivates these claims; it
is not an additional asymptotic requirement.
-/

namespace OMA.S_oeis_a330154

def jump (n v : ℕ) : ℤ :=
  if Nat.Prime v then (n : ℤ) - (v : ℤ) else (n : ℤ) + (v : ℤ)

def admissible (n : ℕ) (used : Finset ℕ) (edges : Finset (ℤ × ℤ))
    (v : ℕ) : Prop :=
  let d := jump n v
  0 < v ∧ v ∉ used ∧ 1 < d ∧ d ∉ edges.image Prod.snd ∧
    ¬ Relation.ReflTransGen (fun x y : ℤ => (x, y) ∈ edges) d (n : ℤ)

noncomputable def nextValue (n : ℕ) (used : Finset ℕ)
    (edges : Finset (ℤ × ℤ)) : ℕ+ :=
  Nat.toPNat' (sInf {v : ℕ | admissible n used edges v})

noncomputable def records : ℕ → Finset ℕ × Finset (ℤ × ℤ) :=
  Nat.rec (motive := fun _ => Finset ℕ × Finset (ℤ × ℤ)) (∅, ∅)
    (fun k s =>
      let n := k + 1
      let v : ℕ := nextValue n s.1 s.2
      (insert v s.1, insert ((n : ℤ), jump n v) s.2))

noncomputable def a (n : ℕ+) : ℕ+ :=
  let s := records n.natPred
  nextValue (n : ℕ) s.1 s.2

theorem main :
    Function.Surjective a ∧
      (∀ n : ℕ+, 1 < n → ∃ m : ℕ+,
        jump (m : ℕ) (a m : ℕ) = ((n : ℕ) : ℤ)) := by
  sorry

end OMA.S_oeis_a330154
