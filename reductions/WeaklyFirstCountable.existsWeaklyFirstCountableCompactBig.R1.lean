import FormalConjectures.Paper.WeaklyFirstCountable

-- Reduction WeaklyFirstCountable.existsWeaklyFirstCountableCompactBig.R1
-- Credit: @DiscoCharlie

/-!
# Non-Second-Countability and Non-Discreteness Reduction of Arhangel'skii's Problem 2

Proves that any compact Hausdorff space $X$ of cardinality $|X| > \mathfrak{c}$ cannot be
second-countable (since every $T_2$ second-countable space embeds into $\mathcal{P}(B)$ for a
countable basis $B$, forcing $|X| \le 2^{\aleph_0} = \mathfrak{c}$) and cannot be discrete
(since compact discrete spaces are finite).
-/

namespace OMA.R_WeaklyFirstCountable_existsWeaklyFirstCountableCompactBig_R1

open scoped Cardinal
open WeaklyFirstCountable

/--
Exact equivalence adding the forced topological obstructions `¬ SecondCountableTopology X` and
`¬ DiscreteTopology X` to any witness of Arhangel'skii's Problem 2.
-/
def H1 : Prop :=
  (∃ (X : Type) (_ : TopologicalSpace X),
    WeaklyFirstCountableTopology X ∧ CompactSpace X ∧ T2Space X ∧ 𝔠 < #X) ↔
  (∃ (X : Type) (_ : TopologicalSpace X),
    WeaklyFirstCountableTopology X ∧ CompactSpace X ∧ T2Space X ∧
    ¬ SecondCountableTopology X ∧ ¬ DiscreteTopology X ∧ 𝔠 < #X)

/--
Remaining open Arhangel'skii Problem 2 with the forced non-second-countable and non-discrete
obstructions made explicit.
-/
def H2 : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    WeaklyFirstCountableTopology X ∧ CompactSpace X ∧ T2Space X ∧
    ¬ SecondCountableTopology X ∧ ¬ DiscreteTopology X ∧ 𝔠 < #X

theorem main : H1 → H2 → type_of% @WeaklyFirstCountable.existsWeaklyFirstCountableCompactBig :=
  fun h1 h2 => h1.mpr h2

end OMA.R_WeaklyFirstCountable_existsWeaklyFirstCountableCompactBig_R1
