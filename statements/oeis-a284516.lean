import Mathlib

/-!
# OEIS A284516

The digit rule applies to the decimal concatenation of the terms. The OEIS entry
gives a prefix at term 353 where testing only the next term can lead to a dead end.
Lexicographic comparisons below therefore use infinite continuations.

Source: https://oeis.org/A284516
Credit: @saphitv
-/

namespace OMA.S_oeis_a284516

/-- Decimal digits of a positive integer, most significant first. -/
def decimal (x : ℕ) : List ℕ := (Nat.digits 10 x).reverse

/-- The decimal word occurs starting at digit position `k`. -/
def WordAt (digits : ℕ → ℕ) (k : ℕ) (word : List ℕ) : Prop :=
  ∀ i : Fin word.length, digits (k + i.val) = word[i]

/-- A gap of `d` intervening digits is a distance of `d+1` between positions.
The nearest other copy may lie on either side. -/
def LegalDigits (digits : ℕ → ℕ) : Prop :=
  ∀ i, digits i < 10 ∧
    IsLeast {r : ℕ | ∃ j ≠ i, digits j = digits i ∧ Nat.dist i j = r} (digits i + 1)

/-- Intrinsic possibility means that the number's own digits can occur in some
legal surrounding digit stream, independently of the previously chosen terms. -/
def PossibleTerm (x : ℕ) : Prop :=
  0 < x ∧ ∃ digits k, LegalDigits digits ∧ WordAt digits k (decimal x)

/-- Index zero is the first term. Boundaries between terms use the combined
length of all earlier decimal words. -/
def Admissible (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ (∀ n, 0 < a n) ∧ Function.Injective a ∧
    ∃ digits, LegalDigits digits ∧ ∀ n,
      WordAt digits (∑ j ∈ Finset.range n, (decimal (a j)).length) (decimal (a n))

/-- After every shared initial segment the next term is the least that allows
an admissible continuation. -/
def IsEarliest (a : ℕ → ℕ) : Prop :=
  Admissible a ∧ ∀ b, Admissible b → ∀ n, (∀ i < n, a i = b i) → a n ≤ b n

/-- Every intrinsically possible positive integer appears in A284516. -/
theorem main : ∃ a : ℕ → ℕ, IsEarliest a ∧ ∀ x, PossibleTerm x → x ∈ Set.range a := by
  sorry

end OMA.S_oeis_a284516
