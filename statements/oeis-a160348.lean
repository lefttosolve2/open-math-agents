import Mathlib

/-!
# A160348: Minimal recursive sequence from the odd Collatz map

Source: https://oeis.org/A160348
Credit: @bufoproover

If the (3x+1)-Collatz conjecture is true, then A160348 is a permutation of
the nonnegative integers. The Collatz conjecture here says that every
positive integer reaches 1 after finitely many steps, possibly zero, where
a step halves an even integer and sends an odd integer x to 3x+1.

The sequence is indexed from 0, with a(0) = 0. For n ≥ 1, the successor
index is (f(2n+1)-1)/2, where f(2n+1) is 3n+2 divided by A006519(3n+2),
the largest power of 2 dividing 3n+2. The same formula fixes index 0.

The minimal recursive sequence is specified by the greedy labeling rule.
Start by labeling index 0 with 0. At each stage take the least unlabeled
index and follow its successors up to, but not including, the first
already labeled index. Label the new indices in reverse orbit order with
consecutive labels starting at the least unused label. Thus a positive
label is larger than the label of its successor. A stage list stores
indices in label order, so position k in that list records label k.
If an orbit never meets the labeled list, the list is left unchanged;
an index never assigned a label has default value 0. A permutation means
that every nonnegative integer occurs exactly once as a sequence value.
-/

namespace OMA.S_oeis_a160348

def collatzStep (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else 3 * x + 1

def CollatzConjecture : Prop :=
  ∀ x : ℕ, 0 < x → ∃ k : ℕ, Nat.iterate collatzStep k x = 1

def indexStep (n : ℕ) : ℕ :=
  let m := 3 * n + 2
  (m / (2 ^ padicValNat 2 m) - 1) / 2

noncomputable def extendLabels (labeled : List ℕ) : List ℕ := by
  classical
  let n := sInf {i : ℕ | i ∉ labeled}
  exact
    if h : ∃ k : ℕ, Nat.iterate indexStep k n ∈ labeled then
      labeled ++ ((List.range (Nat.find h)).map
        (fun k => Nat.iterate indexStep k n)).reverse
    else
      labeled

noncomputable def stage (s : ℕ) : List ℕ :=
  Nat.iterate extendLabels s [0]

noncomputable def a160348 (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ s : ℕ, (stage s)[k]? = some n}

theorem main : CollatzConjecture → Function.Bijective a160348 := by
  sorry

end OMA.S_oeis_a160348
