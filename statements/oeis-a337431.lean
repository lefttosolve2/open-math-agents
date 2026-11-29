import Mathlib

namespace OMA.S_oeis_a337431

def GreatestPrimeFactor (n p : ℕ) : Prop :=
  p.Prime ∧ p ∣ n ∧ ∀ q, q.Prime → q ∣ n → q ≤ p

def IsTerm (k : ℕ) : Prop :=
  ∃ p q, GreatestPrimeFactor (2^k-1) p ∧ GreatestPrimeFactor (2^k+1) q ∧ q < p

def Repeat (k m : ℕ) : Prop :=
  k < m ∧ ∃ p, GreatestPrimeFactor (2^k-1) p ∧ GreatestPrimeFactor (2^m-1) p

def FirstRepeat (k m : ℕ) : Prop :=
  Repeat k m ∧ ∀ j, Repeat k j → m ≤ j

/-- The stated characterization by first repeat, together with the
claimed restriction on the index of that repeat. -/
theorem main : (∀ k, 2 ≤ k → k ≠ 109 → (IsTerm k ↔ ∃ m, FirstRepeat k m)) ∧
    (∀ k m, 2 ≤ k → k ≠ 109 → FirstRepeat k m → m = 2*k ∨ m = 3*k) := by
  sorry

end OMA.S_oeis_a337431
