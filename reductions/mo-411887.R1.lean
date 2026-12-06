import OMAStatements.S_mo_411887

-- Reduction mo-411887.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_411887_R1

open OMA.S_mo_411887

def H1 : Prop := (∀ (S : Set ℝ), IsCompact S → ∀ a : ℝ, IntegrableOn (fun x => (weight a x)^2) S)

def H2 : Prop := (∃ S : Set ℝ, IsOpen S ∧ (∀ n : ℕ, (n:ℝ) ∈ S) ∧ IntegrableOn (fun x => (weight 1 x)^2) S)

def H3 : Prop := ∀ (S : Set ℝ), MeasurableSet S → ∀ a : ℝ, 0 < a →
      IntegrableOn (fun x => (weight a x)^2) S →
      ∀ f : ℝ → ℂ, MemLp f 2 volume →
      (∀ᵐ x ∂volume, x ∉ S → f x = 0) → (¬ (∀ᵐ x ∂volume, f x = 0)) →
      Integrable f

def H4 : Prop := AnalyticOnNhd ℝ (𝓕 f) univ ∧ volume {ξ : ℝ | 𝓕 f ξ = 0} = 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_411887.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_411887_R1
