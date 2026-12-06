import OMAStatements.S_mo_485413

-- Reduction mo-485413.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_485413_R1

open OMA.S_mo_485413

def H1 : Prop := (∀ (d : ℕ) (M : Mat d) (s : ℕ), (M^(2*s)).trace ≤ froSq (M^s))

def H2 : Prop := (∀ (d : ℕ), 3≤d → ∀ (s : ℕ), Odd s → ∀ (μ : Measure (Sphere d))
      [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure],
      0 < (Measure.pi (fun _ : Fin d => μ))
        {w : Fin d → Sphere d | ((walk w)^s).trace < froSq ((walk w)^s)})

def H3 : Prop := (∀ (d : ℕ), 0<d → ∀ (μ : Measure (Sphere d)) [IsProbabilityMeasure μ], iso μ → ∀ k : ℕ,
      (∫ w : Fin k → Sphere d, (walk w).trace ∂Measure.pi (fun _ => μ)) =
        (d:ℝ)*(1-1/(d:ℝ))^k ∧
      (∫ w : Fin k → Sphere d, froSq (walk w) ∂Measure.pi (fun _ => μ)) =
        (d:ℝ)*(1-1/(d:ℝ))^k)

def H4 : Prop := (∀ (d : ℕ), 0<d → ∀ (μ : Measure (Sphere d)) [IsProbabilityMeasure μ],
      orthInvariant μ → iso μ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_485413.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_485413_R1
