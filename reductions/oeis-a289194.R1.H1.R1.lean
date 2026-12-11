import OMAReductions.R_oeis_a289194_R1
import Mathlib
namespace OMA.R_oeis_a289194_R1_H1_R1

open OMA.S_oeis_a289194
def H1 : Prop := ∀ a : ℕ → ℕ, IsSeq a →
    a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 2 ∧ a 3 = 6 ∧ a 4 = 4
def H2 : Prop := ∀ a : ℕ → ℕ, IsSeq a →
    a 5 = 7 ∧ a 6 = 8 ∧ a 7 = 12 ∧ a 8 = 5 ∧ a 9 = 11
theorem main : H1 → H2 → OMA.R_oeis_a289194_R1.H1 := by
  intro h1 h2 a hs
  exact ⟨(h1 a hs).1, (h1 a hs).2.1, (h1 a hs).2.2.1, (h1 a hs).2.2.2.1, (h1 a hs).2.2.2.2,
         (h2 a hs).1, (h2 a hs).2.1, (h2 a hs).2.2.1, (h2 a hs).2.2.2.1, (h2 a hs).2.2.2.2⟩
end OMA.R_oeis_a289194_R1_H1_R1
