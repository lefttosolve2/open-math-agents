import Mathlib

/-!
# A measure of non-reflexivity of Banach spaces
Source: https://mathoverflow.net/questions/443726

Does every value in the interval from one to two occur as the double-limit
measure of a Banach space? Yes. In particular its possible positive values are
not restricted to the two endpoints, which answers the first question negatively.

The supremum is taken over absolute differences of the two iterated limits from
a sequence of primal unit-ball vectors and a sequence of continuous dual
unit-ball functionals. Both inner limits are required at every index and both
outer limits use the ordinary sequential filter. A witness space is real and
complete in its norm. The post mentions endpoint examples and supplies no
answer for intermediate values.
-/

namespace OMA.S_mo_443726

open Filter

def limitGaps (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Set ℝ :=
  {d | ∃ x : ℕ → X, ∃ f : ℕ → (X →L[ℝ] ℝ), ∃ a b : ℕ → ℝ, ∃ A B : ℝ,
    (∀ n, ‖x n‖ ≤ 1) ∧ (∀ m, ‖f m‖ ≤ 1) ∧
    (∀ n, Tendsto (fun m => f m (x n)) atTop (nhds (a n))) ∧
    (∀ m, Tendsto (fun n => f m (x n)) atTop (nhds (b m))) ∧
    Tendsto a atTop (nhds A) ∧ Tendsto b atTop (nhds B) ∧ d = |A - B|}

noncomputable def gamma (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : ℝ :=
  sSup (limitGaps X)

theorem main :
    ∀ t : ℝ, 1 ≤ t → t ≤ 2 →
      ∃ (X : Type) (G : NormedAddCommGroup X) (S : @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
        (_ : @CompleteSpace X G.toUniformSpace), @gamma X G S = t := by
  sorry

end OMA.S_mo_443726
