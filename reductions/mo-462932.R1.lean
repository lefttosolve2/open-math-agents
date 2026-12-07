import OMAStatements.S_mo_462932

-- Reduction mo-462932.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_462932_R1

open OMA.S_mo_462932

def H1 : Prop := (∃ K : ℝ, 0<K ∧ ∀ (n : ℕ) [NeZero n] (k : ZMod n) (A : Set ℝ), MeasurableSet A →
      |(coordinateLaw n k).real A - (gaussianReal 0 1).real A| ≤ K/n)

def H2 : Prop := (∀ (n : ℕ) [NeZero n], dcLaw n = productNormal)

def H3 : Prop := (∀ t : ℝ, charFun productNormal t = ((Real.sqrt (1+t^2))⁻¹ : ℝ))

def H4 : Prop := (0 < gapConstant ∧ ∀ (m : ℝ) (v : ℝ≥0),
      gapConstant ≤ max ‖charFun productNormal 1 - charFun (gaussianReal m v) 1‖
        ‖charFun productNormal 2 - charFun (gaussianReal m v) 2‖)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_462932.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_462932_R1
