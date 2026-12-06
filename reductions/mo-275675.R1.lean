import OMAStatements.S_mo_275675

-- Reduction mo-275675.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_275675_R1

open OMA.S_mo_275675

def H1 : Prop := (∀ n : ℕ, Finite (ConnectedComponents (Configuration n)) ∧
      componentCount n =
        ∑ s : OrientationPattern n, Nat.card (ConnectedComponents (realization s)))

def H2 : Prop := (∀ (n : ℕ) (s : OrientationPattern n), n ≤ 9 →
      (realization s).Nonempty → IsPathConnected (realization s))

def H3 : Prop := (componentCount 3 = 2 ∧ componentCount 4 = 14 ∧ componentCount 5 = 264 ∧
      componentCount 6 = 11904 ∧ componentCount 7 = 1198560 ∧
      componentCount 8 = 257847120 ∧ componentCount 9 = 114950747520)

def H4 : Prop := (∀ n : ℕ, 2 ≤ n →
      (1 + n.choose 2 + n * (n - 2) + 3 * n.choose 4) * labeledTypeCount n ≤
        labeledTypeCount (n + 1)) ∧ (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      |Real.log (componentCount n : ℝ) - 4 * (n : ℝ) * Real.log n| ≤ C * n)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_275675.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_275675_R1
