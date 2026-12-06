import OMAStatements.S_mo_56032

-- Reduction mo-56032.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_56032_R1

open OMA.S_mo_56032

def H1 : Prop := ∀ (T : ℝ) [Fact (0 < T)], (∀ F : Set ℤ, (∃ f : AddCircle T → ℂ, Integrable f haarAddCircle ∧
      (∫ x, ‖f x‖ ∂haarAddCircle) = 1 ∧ ∀ k ∈ F, fourierCoeff f k = 1) ↔ F.Subsingleton)

def H2 : Prop := ∀ (T : ℝ) [Fact (0 < T)], (Metric.infDist (sumChars (T := T) ∅) (outside (T := T) ∅) = 0)

def H3 : Prop := ∀ (T : ℝ) [Fact (0 < T)], (∀ F : Finset ℤ, F.Nonempty → Metric.infDist (sumChars (T := T) F) (outside (T := T) F) = 1)

def H4 : Prop := ∀ (T : ℝ) [Fact (0 < T)], (∀ F : Finset ℤ, (∃ v ∈ outside (T := T) F, dist (sumChars F) v = 1) ↔
      (F : Set ℤ).Subsingleton)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_56032.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_56032_R1
