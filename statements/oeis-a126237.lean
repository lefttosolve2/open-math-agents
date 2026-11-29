import Mathlib

/-!
# A126237: number of distinct codeword lengths in Huffman codes for frequencies 1, ..., n

Source: https://oeis.org/A126237
Credit: statement framework (code trees, Huffman steps with arbitrary tie-breaking) from the
A126235/A126236 statements by @w601sxs; this file states the conjecture of A126237 itself.

A126237 (offset 3): a(n) is the length of row n of A126014, i.e. 1 less than the number of
distinct codeword lengths in a Huffman encoding of n symbols where the k-th symbol has
frequency k.

Conjecture (Dean Hickerson, formula section of the entry): "there are no gaps in the set of
codeword lengths; that is, every integer that's between the minimum and maximum codeword lengths
occurs as a codeword length. If so, then a(n) = A126236(n) - A126235(n). If, in addition, the
conjectured formulas for the min and max lengths are correct, then a(n) = floor(log_2(n)) unless
n has the form 3*2^k-1, in which case a(n) = floor(log_2(n)) - 1."

`main` states both claims for every Huffman tree (every tie-breaking rule):
1. no gaps: every length between the shortest and the longest codeword is a codeword length;
2. the closed form for a(n) = (number of distinct codeword lengths) - 1.
`Nat.log 2 n` is floor(log_2(n)). The statement is made for n >= 2 (a(2) = 0 agrees with the
closed form, since 2 = 3*2^0 - 1).

(The earlier statement of this problem defined a(n) as the closed form itself, so it did not
mention Huffman codes; this file states the conjecture about Huffman codes.)
-/

namespace OMA.S_oeis_a126237

inductive CodeTree
  | leaf (s : ℕ)
  | node (l r : CodeTree)

namespace CodeTree

/-- Total frequency of a tree, where symbol k has frequency k. -/
def weight : CodeTree → ℕ
  | leaf s => s
  | node l r => weight l + weight r

/-- Length of the longest codeword: the largest depth of a leaf. -/
def maxCodewordLength : CodeTree → ℕ
  | leaf _ => 0
  | node l r => max (maxCodewordLength l) (maxCodewordLength r) + 1

/-- Length of the shortest codeword: the smallest depth of a leaf. -/
def minCodewordLength : CodeTree → ℕ
  | leaf _ => 0
  | node l r => min (minCodewordLength l) (minCodewordLength r) + 1

/-- The set of codeword lengths: the depths of the leaves. -/
def codewordLengths : CodeTree → Finset ℕ
  | leaf _ => {0}
  | node l r => (codewordLengths l ∪ codewordLengths r).image (· + 1)

end CodeTree

open CodeTree

/-- One step of Huffman's algorithm on a forest: two trees `a` and `b`, each of weight at most
the weight of every other tree in the forest (i.e. two trees of smallest weight, with any
tie-breaking), are replaced by the tree `node a b`. -/
inductive HuffmanStep : Multiset CodeTree → Multiset CodeTree → Prop
  | merge (F : Multiset CodeTree) (a b : CodeTree)
      (ha : ∀ t ∈ F, a.weight ≤ t.weight) (hb : ∀ t ∈ F, b.weight ≤ t.weight) :
      HuffmanStep (a ::ₘ b ::ₘ F) ({node a b} + F)

/-- The initial forest: one leaf for each symbol 1, ..., n (symbol k has frequency k). -/
def initialForest (n : ℕ) : Multiset CodeTree :=
  (Finset.Icc 1 n).val.map leaf

/-- `T` is the tree produced by some run of Huffman's algorithm on the symbols 1, ..., n. -/
def IsHuffmanTree (n : ℕ) (T : CodeTree) : Prop :=
  Relation.ReflTransGen HuffmanStep (initialForest n) {T}

open Classical in
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      (∃ T : CodeTree, IsHuffmanTree n T) ∧
      ∀ T : CodeTree, IsHuffmanTree n T →
        (∀ ℓ : ℕ, T.minCodewordLength ≤ ℓ → ℓ ≤ T.maxCodewordLength → ℓ ∈ T.codewordLengths) ∧
        T.codewordLengths.card - 1 =
          if (∃ k : ℕ, n + 1 = 3 * 2 ^ k) then Nat.log 2 n - 1 else Nat.log 2 n := by
  sorry

end OMA.S_oeis_a126237
