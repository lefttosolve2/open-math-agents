import OMAStatements.S_mo_295591

-- Reduction mo-295591.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_295591_R1

open OMA.S_mo_295591

def H1 : Prop := (∀ X : ℝ → ℝ, Continuous X → stateY X 0 = 1 ∧
      (∀ t, 0 < stateY X t ∧
        HasDerivAt (stateY X) (-(1 - (X t)^2)*stateY X t) t) ∧
      (∀ t, 0 ≤ t → (∀ s ∈ Icc 0 t, |X s| ≤ 1) → stateY X t ≤ 1))

def H2 : Prop := (∀ X : ℝ → ℝ, Continuous X →
      (1 : ℝ≥0∞) ≤ performance X ∧
        (performance X = 1 ↔ ∀ t, 0 ≤ t → X t = 0))

def H3 : Prop := (∀ X u : ℝ → ℝ, trajectory X u →
      (performance X = 1 →
        ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), u t = 1/2) ∧
      (bangBang u → (1 : ℝ≥0∞) < performance X))

def H4 : Prop := (trajectory (fun _ => 0) (fun _ => 1/2) ∧ performance (fun _ => 0) = 1) ∧ (∀ (X : ℝ → ℝ) (r : ℝ), Continuous X → 0 ≤ r → r < 1 →
      (∀ t, 0 ≤ t → |X t| ≤ r) →
      performance X ≤ ENNReal.ofReal (1/(1-r^2))) ∧ (∀ r : ℝ, 0 < r → r < 1 →
      trajectory (oscillatingState r) (oscillatingControl r) ∧
      bangBang (oscillatingControl r) ∧
      (1 : ℝ≥0∞) < performance (oscillatingState r) ∧
      performance (oscillatingState r) ≤ ENNReal.ofReal (1/(1-r^2))) ∧ (∀ ε : ℝ, 0 < ε → ∃ X u : ℝ → ℝ, trajectory X u ∧ bangBang u ∧
      (1 : ℝ≥0∞) < performance X ∧ performance X ≤ ENNReal.ofReal (1+ε))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_295591.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_295591_R1
