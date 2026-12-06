import OMAStatements.S_mo_70325

-- Reduction mo-70325.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_70325_R1

open OMA.S_mo_70325

def H1 : Prop := (∀ n : ℕ, 2 ≤ n → volume.real (cone n) =
      (volume : Measure (EuclideanSpace ℝ (Fin (n-1)))).real (Metric.ball 0 1) *
      (Real.sqrt (((n-1 : ℕ) : ℝ)/(n:ℝ)))^(n-1) / ((n:ℝ)*Real.sqrt n))

def H2 : Prop := (∀ n : ℕ, volume (parallelepiped (edges n)) = ENNReal.ofReal ((n:ℝ)⁻¹^n))

def H3 : Prop := ∀ n : ℕ, 0<n → ∀ L : X n ≃ₗ[ℝ] X n,
      parallelepiped (L ∘ edges n) ⊆ L '' cone n

def H4 : Prop := (∀ v : Fin n → X n, parallelepiped v ⊆ L '' cone n →
        volume (parallelepiped v) ≤ volume (parallelepiped (L ∘ edges n))) ∧ ENNReal.ofReal (((n:ℝ)⁻¹^n)/ballVolume n) * volume (L '' cone n) ≤
        volume (parallelepiped (L ∘ edges n))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_70325.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_70325_R1
