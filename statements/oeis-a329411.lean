import Mathlib

/-!
# Well-definedness of OEIS A329411

Eric Angelini and Jean-Marc Falcoz, [A329411](https://oeis.org/A329411), November 2019;
existence question and distinction between a greedy procedure and the globally earliest
sequence discussed by M. F. Hasler in that entry and in “Prime sums from neighboring
terms”, OEIS Wiki (2019). Source: OEIS, CC BY-SA 4.0. Formalization: AndrewG179.

Index `i` represents source position `i + 1`. At the first index where two infinite
admissible sequences differ, the earliest has the smaller value. This is global
lexicographic minimality, not unconditional success of the one-step greedy program;
surjectivity onto the positive integers is not part of the defining requirements.
-/

namespace OMA.S_oeis_a329411

/-- No repetitions, all values positive, and exactly two of the three pair sums in
    each consecutive triple are prime. -/
def Valid (f : ℕ → ℕ) : Prop :=
  (∀ i, 0 < f i) ∧ Function.Injective f ∧ ∀ i,
    (([f i + f (i+1), f i + f (i+2), f (i+1) + f (i+2)] : List ℕ).filter Nat.Prime).length = 2

theorem main : ∃ f, Valid f ∧ ∀ g, Valid g → ∀ i : ℕ,
    (∀ j < i, f j = g j) → f i ≤ g i := by
  sorry

end OMA.S_oeis_a329411
