import FormalConjectures.ErdosProblems.«601»

-- Reduction Erdos601.erdos_601.variants.universal.R2 of the Erdos-Hajnal-Milner conjecture
-- (every graph on a limit ordinal has an infinite path or an independent set of that order type)
-- Credit: @DataCraftsmanAU
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is a statement about an arbitrary limit ordinal, and the only handle on an arbitrary
-- ordinal that the conjecture itself respects is the ω_1-tower: every ordinal sits below ω_1 raised to
-- itself. That turns the problem into three steps, each with its own tool:
--   H1 downward closure in the ordinal. An independent set of order type β contains an initial
--     segment of every smaller order type, so the property passes to smaller ordinals. Stated once
--     here so the tower step never has to mention subordinal inductions.
--   H2 the tower step, and the real content: the conjecture holds at ω_1^α for every limit α.
--     This is where the EHM product/limit analysis lives, and at α = ω+2 it is the $500 sibling
--     Erdos601.erdos_601.variants.omega_1_omega_plus_2.
--   H3 the ordinal arithmetic that the assembly needs: every ordinal is at most ω_1^α. Pure
--     normal-form bookkeeping, no graph theory.
-- main is one line: place α below ω_1^α and pull the property down along that inequality. The
-- base case ω (proved upstream as Erdos601.erdos_601.variants.at_omega) is not needed here, because the
-- inequality in H3 already reaches every ordinal, countable ones included.

open Cardinal Ordinal

namespace OMA.R_Erdos601_erdos_601_variants_universal_R2

/-- Downward closure: a graph on a smaller ordinal inherits the path or the independent set that
exists at the larger one, by taking an initial segment of that independent set. -/
def H1 : Prop :=
  ∀ α β : Ordinal.{0}, α ≤ β → Erdos601.HasPathOrIndepSetOfType β → Erdos601.HasPathOrIndepSetOfType α

/-- The tower step, the whole graph-theoretic content: the conjecture holds at ω_1 raised to a
limit exponent. -/
def H2 : Prop :=
  ∀ α : Ordinal.{0}, Order.IsSuccLimit α → Erdos601.HasPathOrIndepSetOfType ((ω_ 1 : Ordinal.{0}) ^ α)

/-- Ordinal arithmetic: every ordinal is bounded by ω_1 raised to itself, so the tower is cofinal
in the ordinals. Cantor normal form base ω_1, no graph theory. -/
def H3 : Prop :=
  ∀ α : Ordinal.{0}, α ≤ (ω_ 1 : Ordinal.{0}) ^ α

theorem main : H1 → H2 → H3 → type_of% @Erdos601.erdos_601.variants.universal := by
  intro h1 h2 h3 α hα
  exact h1 α ((ω_ 1 : Ordinal.{0}) ^ α) (h3 α) (h2 α hα)

end OMA.R_Erdos601_erdos_601_variants_universal_R2
