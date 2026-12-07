import OMAStatements.S_mo_397615

-- Reduction mo-397615.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_397615_R1

open OMA.S_mo_397615

def H1 : Prop := (∀ (n : ℕ) (_ : 1 ≤ n) (x : Fin n → ℝ),
      Integrable (fun t => |empCDF x t - gaussCDF t|) volume ∧
      (∀ f : ℝ → ℝ, LipschitzWith 1 f →
        |(1 / (n : ℝ)) * (∑ i : Fin n, f (x i)) - ∫ y, f y ∂gaussianReal 0 1| ≤ W1emp x) ∧
      (∃ f : ℝ → ℝ, LipschitzWith 1 f ∧
        (1 / (n : ℝ)) * (∑ i : Fin n, f (x i)) - ∫ y, f y ∂gaussianReal 0 1 = W1emp x))

def H2 : Prop := Integrable (fun t => Real.sqrt (gaussCDF t * (1 - gaussCDF t))) volume

def H3 : Prop := 0 < ∫ t : ℝ, Real.sqrt (gaussCDF t * (1 - gaussCDF t))

def H4 : Prop := (∫ t : ℝ, Real.sqrt (gaussCDF t * (1 - gaussCDF t))) ≤ 2 + 2 * Real.sqrt Real.pi ∧ (∀ (n : ℕ) (_ : 1 ≤ n),
      ∫ x, W1emp x ∂gaussPi n ≤
        (∫ t : ℝ, Real.sqrt (gaussCDF t * (1 - gaussCDF t))) / Real.sqrt (n : ℝ)) ∧ (∀ (n : ℕ) (_ : 1 ≤ n),
      (1 / 8 : ℝ) / Real.sqrt (n : ℝ) ≤ ∫ x, W1emp x ∂gaussPi n) ∧ (∀ (n d : ℕ) (_ : 1 ≤ n) (hd : 1 ≤ d),
      (∀ x : Fin n × Fin d → ℝ, W1emp (fun i => x (i, ⟨0, hd⟩)) ≤ W1empD x) ∧
      (1 / 8 : ℝ) / Real.sqrt (n : ℝ) ≤ ∫ x, W1emp (fun i => x (i, ⟨0, hd⟩)) ∂gaussPiD n d ∧
      (1 / 8 : ℝ) / Real.sqrt (n : ℝ) ≤ ∫ x, W1empD x ∂gaussPiD n d)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_397615.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_397615_R1
