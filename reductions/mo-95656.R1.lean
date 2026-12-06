import OMAStatements.S_mo_95656

-- Reduction mo-95656.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_95656_R1

open OMA.S_mo_95656

def H1 : Prop := ∀ (μ:Measure Ω) (X:ℝ→Ω→E) (y:E)
    (hm:∀ s t:ℝ, Measurable (fun ω=>dist (X s ω) (X t ω)))
    (hy:∀ t:ℝ, Measurable (fun ω=>dist (X t ω) y))
    {p γ β K:ℝ} (hp:0 < p) (hγ:0 < γ) (hgap:γ*p < β) (hK:0 ≤ K)
    (hc:∀ᵐ ω ∂μ, ContinuousOn (fun t=>X t ω) I)
    (hinc:∀ s∈I, ∀ t∈I, (∫⁻ ω, ENNReal.ofReal ((dist (X s ω) (X t ω))^p) ∂μ)
      ≤ ENNReal.ofReal (K * (dist s t)^(1+β))), AEMeasurable (fun ω=>seminorm (fun t=>X t ω) γ) μ

def H2 : Prop := ∀ (μ:Measure Ω) (X:ℝ→Ω→E) (y:E)
    (hm:∀ s t:ℝ, Measurable (fun ω=>dist (X s ω) (X t ω)))
    (hy:∀ t:ℝ, Measurable (fun ω=>dist (X t ω) y))
    {p γ β K:ℝ} (hp:0 < p) (hγ:0 < γ) (hgap:γ*p < β) (hK:0 ≤ K)
    (hc:∀ᵐ ω ∂μ, ContinuousOn (fun t=>X t ω) I)
    (hinc:∀ s∈I, ∀ t∈I, (∫⁻ ω, ENNReal.ofReal ((dist (X s ω) (X t ω))^p) ∂μ)
      ≤ ENNReal.ofReal (K * (dist s t)^(1+β))), AEMeasurable (fun ω=>fullNorm (fun t=>X t ω) γ y) μ

def H3 : Prop := ∀ (μ:Measure Ω) (X:ℝ→Ω→E) (y:E)
    (hm:∀ s t:ℝ, Measurable (fun ω=>dist (X s ω) (X t ω)))
    (hy:∀ t:ℝ, Measurable (fun ω=>dist (X t ω) y))
    {p γ β K:ℝ} (hp:0 < p) (hγ:0 < γ) (hgap:γ*p < β) (hK:0 ≤ K)
    (hc:∀ᵐ ω ∂μ, ContinuousOn (fun t=>X t ω) I)
    (hinc:∀ s∈I, ∀ t∈I, (∫⁻ ω, ENNReal.ofReal ((dist (X s ω) (X t ω))^p) ∂μ)
      ≤ ENNReal.ofReal (K * (dist s t)^(1+β))), (∫⁻ ω, (seminorm (fun t=>X t ω) γ)^p ∂μ)
      ≤ ENNReal.ofReal ((chainConstant γ)^p * (K / (1-ratio (β-γ*p))))

def H4 : Prop := ∀ (μ:Measure Ω) (X:ℝ→Ω→E) (y:E)
    (hm:∀ s t:ℝ, Measurable (fun ω=>dist (X s ω) (X t ω)))
    (hy:∀ t:ℝ, Measurable (fun ω=>dist (X t ω) y))
    {p γ β K:ℝ} (hp:0 < p) (hγ:0 < γ) (hgap:γ*p < β) (hK:0 ≤ K)
    (hc:∀ᵐ ω ∂μ, ContinuousOn (fun t=>X t ω) I)
    (hinc:∀ s∈I, ∀ t∈I, (∫⁻ ω, ENNReal.ofReal ((dist (X s ω) (X t ω))^p) ∂μ)
      ≤ ENNReal.ofReal (K * (dist s t)^(1+β))), ∀ M:ℝ, (∫⁻ ω, (ENNReal.ofReal (dist (X 0 ω) y))^p ∂μ) ≤ ENNReal.ofReal M →
      (∫⁻ ω, (fullNorm (fun t=>X t ω) γ y)^p ∂μ) ≤ (3:ℝ≥0∞)^p *
        (ENNReal.ofReal M + ENNReal.ofReal ((chainConstant γ)^p * (K / (1-ratio (β-γ*p)))))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_95656.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_95656_R1
