import Mathlib

/-!
# A304178: Number of distinct sets of palindrome prefix lengths, over all binary palindromes of length n.

Source: https://oeis.org/A304178
Credit: @bufoproover

Claesson's conjecture: for every integer n ≥ 3, a(n+1) is the number of
Wilf-classes of Hertzsprung patterns of length n. ([oeis.org](https://oeis.org/A304178))

The index m in a(m) is the word length. For each palindrome over the alphabet
{0, 1} of length m, form the set of lengths k from 1 through m for which the
first k letters form a palindrome. The empty prefix is excluded and the whole
word is included. Count each distinct set once, regardless of how many words
give that set. ([akc.is](https://akc.is/papers/036-From-Hertzsprungs-problem-to-pattern-rewriting-systems.pdf))

A Hertzsprung pattern of length n is a permutation of length n. In the
formalization, both positions and values of a length-m permutation are
numbered from 0 through m−1. An occurrence is a contiguous block starting at
an offset d with 0 ≤ d and d+n ≤ m, whose entries are the corresponding
pattern entries plus a single integer constant. ([arxiv.org](https://arxiv.org/pdf/2012.15309v2.pdf))

A permutation avoids a pattern if it has no such occurrence. Two length-n
patterns are Wilf-equivalent if, for every m ≥ 0, the numbers of length-m
permutations avoiding the respective patterns are equal. Each equivalence
class is counted once.
-/

namespace OMA.S_oeis_a304178

noncomputable def palindromePrefixLengths (w : List Bool) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 w.length).filter (fun k => List.Palindrome (w.take k))

noncomputable def a304178 (m : ℕ) : ℕ := by
  classical
  exact (((Finset.univ : Finset (Fin m → Bool)).filter
    (fun w => List.Palindrome (List.ofFn w))).image
    (fun w => palindromePrefixLengths (List.ofFn w))).card

def containsHertzsprung {n m : ℕ} (σ : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin m)) : Prop :=
  ∃ (d : ℕ) (h : d + n ≤ m) (c : ℤ), ∀ i : Fin n,
    ((π ⟨d + i.val, lt_of_lt_of_le (Nat.add_lt_add_left i.isLt d) h⟩).val : ℤ) =
      ((σ i).val : ℤ) + c

noncomputable def avoidanceCount {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) : ℕ :=
  Nat.card {π : Equiv.Perm (Fin m) // ¬ containsHertzsprung σ π}

noncomputable def wilfSetoid (n : ℕ) : Setoid (Equiv.Perm (Fin n)) :=
  Setoid.ker (fun σ : Equiv.Perm (Fin n) => avoidanceCount σ)

theorem main : ∀ n : ℕ, 3 ≤ n →
    a304178 (n + 1) = Nat.card (Quotient (wilfSetoid n)) := by
  sorry

end OMA.S_oeis_a304178
