import Mathlib

/-!
# Exact number of flips required to sort a burnt stack of pancakes

Source: G. Jaeger and N. Oijid, 'Exact number of flips required to sort a burnt stack of
pancakes', arXiv:2601.09447, Theorem 4 (https://arxiv.org/abs/2601.09447).
Credit: @derdennis123

Conventions of the paper, as stated in its abstract and Section 1: a stack of `n` burnt pancakes
is a list of signed integers written from the top of the stack downwards; the absolute value is
the size of the pancake, and the sign is negative exactly when the burnt side of that pancake is
face up. A flip of the top `k` pancakes reverses their order and turns each of them over, i.e.
it reverses the first `k` entries and negates their signs. The instance studied is the initial
stack `[-1, -2, ..., -n]` (sizes decreasing top to bottom, all burnt sides face up) and the
target stack `[1, 2, ..., n]` (sizes increasing top to bottom, all burnt sides face down).
`T n` is the minimum number of flips that turns the initial stack into the target stack; this is
the quantity called `T(n)` in the paper.

Check of the convention against the source: the two explicit optimal flipping sequences printed
in Section 4 of the paper (37 flips for `n = 24`, 40 flips for `n = 26`) sort
`[-1, ..., -n]` into `[1, ..., n]` under the flip defined below.

The paper proves `T n = 3n/2 + 3/2` for `n ≡ 1 mod 4`, `n ≥ 29` (Theorem 4), and, together with
Heydari and Sudborough (1997), for every odd `n ≥ 19` (Corollary 1); for even `n ≥ 14` it proves
`T n ∈ {3n/2 + 1, 3n/2 + 2}` (Corollary 2) and leaves the exact value open. The statement below
is Theorem 4.
-/

namespace OMA.S_arxiv_2601_09447

/-- Flip the top `k` pancakes of the stack: reverse their order and turn each of them over. -/
def flipTop (k : ℕ) (s : List ℤ) : List ℤ :=
  ((s.take k).map fun a => -a).reverse ++ s.drop k

/-- Apply a sequence of flips, in the given order, to a stack. -/
def applyFlips : List ℕ → List ℤ → List ℤ
  | [], s => s
  | k :: ks, s => applyFlips ks (flipTop k s)

/-- The initial stack of `n` burnt pancakes: `[-1, -2, ..., -n]`, top to bottom. -/
def startStack (n : ℕ) : List ℤ := (List.range n).map fun i => -((i : ℤ) + 1)

/-- The sorted stack of `n` burnt pancakes: `[1, 2, ..., n]`, top to bottom. -/
def targetStack (n : ℕ) : List ℤ := (List.range n).map fun i => (i : ℤ) + 1

/-- A legal flipping sequence for a stack of `n` pancakes flips between `1` and `n` pancakes at a
time. -/
def IsFlipSeq (n : ℕ) (fs : List ℕ) : Prop := ∀ k ∈ fs, 1 ≤ k ∧ k ≤ n

/-- The flipping sequence `fs` sorts the initial stack of `n` pancakes. -/
def Sorts (n : ℕ) (fs : List ℕ) : Prop :=
  IsFlipSeq n fs ∧ applyFlips fs (startStack n) = targetStack n

/-- `T n`: the minimum number of flips that sorts the initial stack `[-1, ..., -n]`. -/
noncomputable def T (n : ℕ) : ℕ := sInf {k : ℕ | ∃ fs : List ℕ, Sorts n fs ∧ fs.length = k}

/-- Theorem 4 of arXiv:2601.09447: for every `n ≥ 29` with `n ≡ 1 (mod 4)`, the minimum number
of flips needed to sort the stack `[-1, ..., -n]` is exactly `(3n + 3) / 2`. -/
theorem main : ∀ n : ℕ, 29 ≤ n → n % 4 = 1 → T n = (3 * n + 3) / 2 := by
  sorry

end OMA.S_arxiv_2601_09447
