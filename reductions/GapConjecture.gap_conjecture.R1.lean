import FormalConjectures.Wikipedia.GapConjecture

/-! Reduction of the gap conjecture into the fixed-generating-set gap phenomenon and the
word-metric comparison between finite generating sets.  These are different inputs: the first is
the geometric group-theoretic core, while the second is elementary Cayley-ball combinatorics. -/

namespace OMA.R_GapConjecture_gap_conjecture_R1

open Filter GromovPolynomialGrowth
open scoped Topology

/-- The gap phenomenon for one fixed finite generating set. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (T : Set G), T.Finite → Subgroup.closure T = ⊤ →
    (∀ d : ℕ, ∃ C : ℕ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ d ≤ (GrowthFunction T (C * n) : ℝ)) →
    ∃ C : ℕ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, Real.exp (Real.sqrt (n : ℝ)) ≤
        (GrowthFunction T (C * n) : ℝ)

/-- Linearly rescaled growth lower bounds transfer between finite generating sets. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (S T : Set G),
    S.Finite → Subgroup.closure S = ⊤ → T.Finite → Subgroup.closure T = ⊤ →
    ∀ C : ℕ, 0 < C →
      (∀ᶠ n : ℕ in atTop, Real.exp (Real.sqrt (n : ℝ)) ≤
        (GrowthFunction T (C * n) : ℝ)) →
      ∃ D : ℕ, 0 < D ∧
        ∀ᶠ n : ℕ in atTop, Real.exp (Real.sqrt (n : ℝ)) ≤
          (GrowthFunction S (D * n) : ℝ)

theorem main : H1 → H2 → type_of% @GapConjecture.gap_conjecture := by
  intro hcore htransfer G _inst S hSfin hSclosure hsuper
  obtain ⟨T, hTfin, hTclosure, hTsuper⟩ := hsuper
  obtain ⟨C, hCpos, hC⟩ := hcore G T hTfin hTclosure hTsuper
  exact htransfer G S T hSfin hSclosure hTfin hTclosure C hCpos hC

end OMA.R_GapConjecture_gap_conjecture_R1
