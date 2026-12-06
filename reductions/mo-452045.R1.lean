import OMAStatements.S_mo_452045

-- Reduction mo-452045.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_452045_R1

open OMA.S_mo_452045

def H1 : Prop := (∀ (V : Type) (G : SimpleGraph V),
      IsSelfComplementary G →
        (IsBerge G ↔ ∀ k : ℕ, 2 ≤ k → ¬ HasInducedCopy (oddCycleGraph k) G))

def H2 : Prop := (∀ n : ℕ, ∃ S : Finset (SimpleGraph (Fin (4 * n))),
      S.card = 2 ^ (n ^ 2) ∧ ∀ G ∈ S, IsSelfComplementary G ∧ IsBerge G ∧ IsPerfect G)

def H3 : Prop := (∀ n : ℕ, 2 ≤ n → ∃ G : SimpleGraph (Fin (4 * n + 1)),
      IsSelfComplementary G ∧ ¬ IsBerge G ∧ ¬ IsPerfect G)

def H4 : Prop := ((∀ n : ℕ, ∀ G ∈ phiSelfCompGraphs n, IsSelfComplementary G) ∧
     (∀ n : ℕ, (phiSelfCompGraphs n).card = 2 ^ (2 * n ^ 2)) ∧
     (∀ n : ℕ, (((phiSelfCompGraphs n).filter IsBerge).card : ℝ) ≤
       (1023 / 1024 : ℝ) ^ (n / 5) * ((phiSelfCompGraphs n).card : ℝ)) ∧
     (∀ n : ℕ, (((phiSelfCompGraphs n).filter IsPerfect).card : ℝ) ≤
       (1023 / 1024 : ℝ) ^ (n / 5) * ((phiSelfCompGraphs n).card : ℝ)) ∧
     Filter.Tendsto
       (fun n : ℕ =>
         (((phiSelfCompGraphs n).filter IsBerge).card : ℝ) / ((phiSelfCompGraphs n).card : ℝ))
       Filter.atTop (nhds 0) ∧
     Filter.Tendsto
       (fun n : ℕ =>
         (((phiSelfCompGraphs n).filter IsPerfect).card : ℝ) / ((phiSelfCompGraphs n).card : ℝ))
       Filter.atTop (nhds 0))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_452045.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_452045_R1
