import OMAStatements.S_mo_81423

-- Reduction mo-81423.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_81423_R1

open OMA.S_mo_81423

def H1 : Prop := (∀ m : ℕ,
      optValue 1 (BestOrWorst (2 * m + 1)) = ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) ∧
      optValue 1 (BestOrWorst (2 * m + 2)) = ((m : ℝ) + 1) / (2 * (m : ℝ) + 1))

def H2 : Prop := (∀ n : ℕ, 1 ≤ n →
      Adapted (halfRule n) ∧
      (successProb 1 (BestOrWorst n) (halfRule n) : ℝ) = optValue 1 (BestOrWorst n))

def H3 : Prop := Tendsto (fun m : ℕ => optValue 1 (Median (2 * m + 1))) atTop (𝓝 0)

def H4 : Prop := Tendsto (fun n : ℕ => optValue 2 (BestAndWorst n)) atTop (𝓝 (Real.exp (-2)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_81423.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_81423_R1
