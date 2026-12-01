import Mathlib

/-!
# A126236: Maximum length of a codeword in Huffman encoding of n symbols of frequencies 1..n

Source: https://oeis.org/A126236

Huffman coding builds an optimal binary prefix code for `n` symbols with given frequencies: the
two least frequent symbols/trees are merged repeatedly, until one tree is left; a codeword is the
label of a leaf, and its length is the depth of that leaf. The maximum codeword length is
therefore the height of the Huffman tree.

Encoding: a tree is represented by the pair `(total frequency, height)`, which is all the greedy
algorithm needs. `mergeStep` merges the two lightest trees of a list sorted by frequency, where
the merged tree has the summed frequency and height `max h1 h2 + 1` (both subtrees grow by one
edge); `insertTree` puts it back in order. `huffman` iterates this `n - 1` times, starting with
the `n` leaves `(1, 0), (2, 0), ..., (n, 0)`, i.e. symbol `k` has frequency `k` as the entry
requires, and reads off the height of the only remaining tree. For `n = 1` the single symbol
needs the empty codeword, so `a 1 = 0`; the entry starts at `n = 2`.

Conjecture (the entry's FORMULA section): a(n) = floor(log_2 n) + floor(log_2 (2n/3)), i.e.
`Nat.log2 n + Nat.log2 (2 * n / 3)` for `n >= 2` (the second summand is `-1` at `n = 1`, so that
case is excluded). This is `main`. The entry records the conjecture as settled (K. Szewczyk,
2026), so `main` is stated here as the formal target rather than as an open problem.

Checks: the values of `a` for `n = 2, ..., 48` agree with the entry's data, and with the example
"A Huffman code for n=8 is (1->00000, 2->00001, 3->0001, 4->001, 5->010, 6->011, 7->10, 8->11),
the longest codewords have length a(8)=5". The two-lightest-first rule leaves the tie between
equal frequencies open; the height given here does not depend on that tie for the frequencies
`1, ..., n` (`n <= 200` checked), which is why the sequence is well defined.
-/

namespace OMA.S_oeis_a126236

/-- Insert a tree into a list of trees ordered by nondecreasing total frequency. -/
def insertTree (x : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [x]
  | y :: ys => if x.1 ≤ y.1 then x :: y :: ys else y :: insertTree x ys

/-- One step of Huffman's algorithm on a list of trees ordered by nondecreasing frequency: merge
the two lightest trees, whose total frequency is the sum and whose height is one more than the
larger of the two heights, and reinsert the result. -/
def mergeStep : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | [_] => []
  | x :: y :: rest => insertTree (x.1 + y.1, max x.2 y.2 + 1) rest

/-- The Huffman tree of the `n` symbols of frequencies `1, 2, ..., n`, as the pair
(total frequency, height). -/
def huffman (n : ℕ) : ℕ × ℕ :=
  ((mergeStep^[n - 1] ((List.range n).map fun i => (i + 1, 0))).head?).getD (0, 0)

/-- A126236(n): the maximum length of a codeword in a Huffman encoding of `n` symbols whose `k`-th
symbol has frequency `k`, i.e. the height of the Huffman tree. -/
def a (n : ℕ) : ℕ := (huffman n).2

theorem main : ∀ n : ℕ, 2 ≤ n → a n = Nat.log2 n + Nat.log2 (2 * n / 3) := by
  sorry

end OMA.S_oeis_a126236
