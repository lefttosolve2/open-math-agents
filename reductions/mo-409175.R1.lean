import OMAStatements.S_mo_409175

-- Reduction mo-409175.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_409175_R1

open OMA.S_mo_409175

def H1 : Prop := (∃ (X Y : ℕ → M) (W : M), W ≠ 1 ∧
      (∀ n, (X n).PosDef ∧ (Y n).PosDef ∧ IsPolarFactor W (X n * Y n)) ∧
      Tendsto (fun n => matrixComm (X n) (Y n)) atTop (𝓝 0) ∧
      Tendsto (fun n => normalComm (X n * Y n)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun _ : ℕ => W) atTop (𝓝 1) ∧
      (∃ H₀ : M, H₀.IsHermitian ∧ NormedSpace.exp (Complex.I • H₀) = W) ∧
      ∀ H : ℕ → M, (∀ n, NormedSpace.exp (Complex.I • H n) = W) →
        ¬ Tendsto H atTop (𝓝 0))

def H2 : Prop := (∃ X Y : ℕ → M, (∀ n, (X n).PosDef ∧ (Y n).PosDef) ∧
      Tendsto (fun n => matrixComm (X n) (Y n)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n => normalComm (X n * Y n)) atTop (𝓝 0))

def H3 : Prop := TwoDimensionalFormula

def H4 : Prop := ThreeDimensionalFailure

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_409175.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_409175_R1
