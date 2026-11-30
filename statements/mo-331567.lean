import Mathlib

/-!
# Short Brunnian words in solvable groups

Source: https://mathoverflow.net/questions/331567
Credit: @petepp2

A word `W` in `n` letters is Brunnian for a group `G` if it is not a law of `G` but becomes trivial
whenever one of the letters is set to `1`. In non-nilpotent groups left-normed commutators are
Brunnian but have exponential length. In non-solvable groups binary-tree commutators give
polynomial length.

Is there a solvable group `G` with Brunnian words `W_n` in `n` letters of length polynomial in
`n`? The poser expects not, and we state that negative answer. Length is the length of the
reduced word.
-/

namespace OMA.S_mo_331567

/-- `W` is a Brunnian word for `G`. -/
def IsBrunnian (G : Type) [Group G] {n : ℕ} (W : FreeGroup (Fin n)) : Prop :=
  (∃ g : Fin n → G, FreeGroup.lift g W ≠ 1) ∧
    ∀ h : Fin n → G, (∃ i, h i = 1) → FreeGroup.lift h W = 1

/-- MathOverflow 331567: no solvable group has Brunnian words of polynomial length. -/
theorem main : ¬ ∃ (G : Type) (_ : Group G), Group.IsSolvable G ∧ ∃ C k : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∃ W : FreeGroup (Fin n), IsBrunnian G W ∧ W.toWord.length ≤ C * n ^ k := by
  sorry

end OMA.S_mo_331567
