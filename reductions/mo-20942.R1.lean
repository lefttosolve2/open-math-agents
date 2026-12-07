import OMAStatements.S_mo_20942

-- Reduction mo-20942.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_20942_R1

open OMA.S_mo_20942

def H1 : Prop := ∀ (a t b σ : ℝ) (Oa Ob : ℝ≥0), a < t → t < b → 0 < σ →
      (∀ (ya yb z : ℝ),
        gaussianPDFReal 0 (var1 a t σ Oa) (z - ya) *
          gaussianPDFReal 0 (var2 t b σ Ob) (yb - z) /
          gaussianPDFReal 0 (var1 a t σ Oa + var2 t b σ Ob) (yb - ya) =
        gaussianPDFReal (condMean (var1 a t σ Oa) (var2 t b σ Ob) ya yb)
          (condVar (var1 a t σ Oa) (var2 t b σ Ob)) z)

def H2 : Prop := ∀ (a t b σ : ℝ) (Oa Ob : ℝ≥0), (∀ (ya yb : ℝ) (f : ℝ → ℝ),
        ∫ z : ℝ, f z * gaussianPDFReal 0 (var1 a t σ Oa) (z - ya) *
            gaussianPDFReal 0 (var2 t b σ Ob) (yb - z) =
          gaussianPDFReal 0 (var1 a t σ Oa + var2 t b σ Ob) (yb - ya) *
            ∫ z : ℝ, f z ∂(gaussianReal (condMean (var1 a t σ Oa) (var2 t b σ Ob) ya yb)
              (condVar (var1 a t σ Oa) (var2 t b σ Ob))))

def H3 : Prop := ∀ (a t b σ : ℝ) (Oa Ob : ℝ≥0), (∀ (μ₀ : ℝ) (V₀ : ℝ≥0), 0 < V₀ →
        ∀ (h : ℝ → ℝ → ℝ → ℝ≥0∞), Measurable (fun q : ℝ × ℝ × ℝ => h q.1 q.2.1 q.2.2) →
          ∫⁻ ω, h (ω.1 + ω.2.2.2.1) (ω.1 + ω.2.1) (ω.1 + ω.2.1 + ω.2.2.1 + ω.2.2.2.2)
              ∂(jointMeasure a t b σ μ₀ V₀ Oa Ob) =
            ∫⁻ ya, ∫⁻ yb,
              gaussianPDF μ₀ (V₀ + Oa) ya *
              gaussianPDF (postMeanA μ₀ ya V₀ Oa) (postVar1 a t σ V₀ Oa + var2 t b σ Ob) yb *
              (∫⁻ z, h ya z yb ∂(gaussianReal (postMean a t b σ μ₀ ya yb V₀ Oa Ob)
                (postVar a t b σ V₀ Oa Ob))))

def H4 : Prop := ∀ (a t b σ : ℝ) (Oa Ob : ℝ≥0), (∀ (μ₀ ya yb : ℝ),
        Tendsto (fun V₀ : ℝ≥0 => postMean a t b σ μ₀ ya yb V₀ Oa Ob) atTop
          (nhds (condMean (var1 a t σ Oa) (var2 t b σ Ob) ya yb)) ∧
        Tendsto (fun V₀ : ℝ≥0 => (postVar a t b σ V₀ Oa Ob : ℝ)) atTop
          (nhds (condVar (var1 a t σ Oa) (var2 t b σ Ob) : ℝ)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_20942.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_20942_R1
