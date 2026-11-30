import Mathlib

/-!
# Interchanging limits

Source: https://mathoverflow.net/questions/488197
Credit: @marcusbuffett

The coordinate evaluation on ℕ × Y, for Y a subset of the space of
binary sequences, is double-limit continuous precisely in the sense
asked here if the two iterated limits agree whenever both exist.
For binary sequences, convergence is equivalent to eventual equality.
We show that every such Y is countable, which also rules out a nonempty
perfect Y in the product topology.
-/

namespace OMA.S_mo_488197

open Filter

def DoubleLimitContinuous (Y : Set (ℕ → Bool)) : Prop :=
  ∀ (x : ℕ → ℕ) (y : ℕ → ℕ → Bool) (a b : ℕ → Bool) (u v : Bool),
    (∀ n, y n ∈ Y) →
    (∀ m, ∀ᶠ n in atTop, y n (x m) = a m) →
    (∀ n, ∀ᶠ m in atTop, y n (x m) = b n) →
    (∀ᶠ m in atTop, a m = u) →
    (∀ᶠ n in atTop, b n = v) →
    u = v

theorem main :
  (∀ Y : Set (ℕ → Bool), DoubleLimitContinuous Y → Y.Countable) ∧
    ¬ ∃ Y : Set (ℕ → Bool), Perfect Y ∧ Y.Nonempty ∧ DoubleLimitContinuous Y := by
  sorry

end OMA.S_mo_488197
