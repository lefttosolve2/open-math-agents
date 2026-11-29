import OMAReductions.R_oeis_a025358_R1
import Mathlib

/-!
Bounded range n ≤ 100: the kernel evaluates the count of four-nonzero-square representations
for every even n ≤ 100; the even n with exactly two representations are 34, 36, 50, 54, 68, 74, 86, 94.
-/

namespace A025358Bounded

open OMA.S_oeis_a025358

set_option maxRecDepth 100000 in
private theorem table : ∀ n : ℕ, n < 101 →
    (n % 2 = 1 ∨ n = 34 ∨ n = 36 ∨ n = 50 ∨ n = 54 ∨ n = 68 ∨ n = 74 ∨ n = 86 ∨ n = 94 ∨
      ways4 n ≠ 2) := by
  decide +kernel

theorem bounded : OMA.R_oeis_a025358_R1.H1 := by
  intro n hw hn he
  have hpar : n % 2 ≠ 1 := by
    rcases he with ⟨k, hk⟩
    omega
  rcases table n (by omega) with h | h | h | h | h | h | h | h | h | h
  · exact absurd h hpar
  · exact Or.inr ⟨0, by omega⟩
  · exact Or.inl ⟨1, le_refl 1, by omega⟩
  · exact Or.inr ⟨0, by omega⟩
  · exact Or.inr ⟨0, by omega⟩
  · exact Or.inl ⟨1, le_refl 1, by omega⟩
  · exact Or.inr ⟨0, by omega⟩
  · exact Or.inr ⟨0, by omega⟩
  · exact Or.inr ⟨0, by omega⟩
  · exact absurd hw h

end A025358Bounded

theorem OMA.solution : OMA.R_oeis_a025358_R1.H1 := A025358Bounded.bounded
