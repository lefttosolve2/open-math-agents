import OMAStatements.S_mo_327780

-- Reduction mo-327780.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_327780_R1

open OMA.S_mo_327780

def H1 : Prop := ∀ (n : ℕ), 1 ≤ n → ∀ (p : ℝ), 1 ≤ p → ∀ (c : ℝ), 0 < c →
    ∀ (Q : Fin n → ℝ), Q ∈ simplex n → ∀ (f : (Fin n → ℝ) → ℝ),
    ConvexOn ℝ (simplex n) f → ContinuousOn f (simplex n) →
    (∀ ε : ℝ, 0 < ε → ∃ P ∈ feasibleReg p ε c Q, IsMinOn f (feasibleReg p ε c Q) P)

def H2 : Prop := ∀ (n : ℕ), Tendsto (fun ε => sInf (f '' feasibleReg p ε c Q)) (𝓝[>] 0)
      (𝓝 (sInf (f '' feasible p c Q)))

def H3 : Prop := ∀ (n : ℕ), ∀ Pε : ℝ → (Fin n → ℝ),
      (∀ ε : ℝ, 0 < ε → Pε ε ∈ feasibleReg p ε c Q ∧ IsMinOn f (feasibleReg p ε c Q) (Pε ε)) →
      Tendsto (fun ε => Metric.infDist (Pε ε)
          {P | P ∈ feasible p c Q ∧ IsMinOn f (feasible p c Q) P}) (𝓝[>] 0) (𝓝 0)

def H4 : Prop := ∀ (n : ℕ), ∀ Pstar : Fin n → ℝ, {P | P ∈ feasible p c Q ∧ IsMinOn f (feasible p c Q) P} = {Pstar} →
        Tendsto Pε (𝓝[>] 0) (𝓝 Pstar)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_327780.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_327780_R1
