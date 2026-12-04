import Mathlib

/-!
# A284516: Lexicographically earliest sequence of unique numbers such that for each digit d the gap to the nearest other digit d is equal to d

Source: https://oeis.org/A284516
Credit: @bufoproover

It can be conjectured that any number which is not an intrinsically impossible term
will eventually appear.

A valid sequence is an infinite sequence of distinct positive integers with first
term 1. Concatenate their usual decimal expansions from left to right, without
leading zeros or separators. For every occurrence of a digit d from 0 through 9,
there must be another occurrence of d exactly d + 1 positions away in either
direction, and none closer. Thus the gap counts intervening digits, including
across term boundaries.

Lean uses zero-based indices for terms and digit positions, so a 0 is the
source's a(1). A positive integer is admissible, meaning not intrinsically
impossible, if it occurs as a term of some infinite valid sequence. The conjecture
asserts that there is a lexicographically least infinite valid sequence and that
every admissible integer occurs in it at a finite term index. Lexicographic order
compares the numerical terms at the first index where two sequences differ.
-/

namespace OMA.S_oeis_a284516

def digitAt (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  ((List.range (i + 1)).flatMap (fun n => (Nat.digits 10 (a n)).reverse)).getD i 0

def Valid (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ Function.Injective a ∧ (∀ n, 0 < a n) ∧
    ∀ i : ℕ,
      let d := digitAt a i
      (∃ j : ℕ, j ≠ i ∧ digitAt a j = d ∧ Nat.dist i j = d + 1) ∧
        (∀ j : ℕ, j ≠ i → digitAt a j = d → d + 1 ≤ Nat.dist i j)

def Admissible (m : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, Valid a ∧ m ∈ Set.range a

theorem main :
    ∃ a : ℕ → ℕ, Valid a ∧
      (∀ b : ℕ → ℕ, Valid b →
        a = b ∨ @Pi.Lex ℕ (fun _ => ℕ) Nat.lt (fun {_i : ℕ} => Nat.lt) a b) ∧
      (∀ m : ℕ, Admissible m → m ∈ Set.range a) := by
  sorry

end OMA.S_oeis_a284516
