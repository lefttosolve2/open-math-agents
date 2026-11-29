import Mathlib

/-!
# A positive-measure subset of [0,1] meets a translate of a countable subgroup, almost surely

Source: https://mathoverflow.net/questions/210316
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

Question: "Let $A \subset [0,1]$ be a Borel-measurable set with strictly positive Lebesgue measure.
Does there necessarily exist a countable subgroup $G$ of $\mathbb{R}$ such that the set
$\{ t \in [0,1] : (t+G) \cap A \neq \emptyset \}$ has Lebesgue measure 1?"

`main` says exactly this: for every measurable `A ⊆ [0,1]` of positive Lebesgue measure there is a
countable additive subgroup `G` of `ℝ` such that the set of `t ∈ [0,1]` for which `t + g ∈ A` for
some `g ∈ G` (i.e. `(t + G) ∩ A ≠ ∅`) has Lebesgue measure 1. The answer is yes (take `G = ℚ`, by
the Lebesgue density theorem).
-/

namespace OMA.S_mo_210316

theorem main : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Icc (0 : ℝ) 1 →
    0 < MeasureTheory.volume A →
    ∃ G : AddSubgroup ℝ, (G : Set ℝ).Countable ∧
      MeasureTheory.volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ g ∈ G, t + g ∈ A} = 1 := by sorry

end OMA.S_mo_210316
