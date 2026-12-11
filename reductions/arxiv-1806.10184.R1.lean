import OMAStatements.S_arxiv_1806_10184

-- Reduction arxiv-1806.10184.R1 of Geometrical Properties of the Mean-Median Map
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_1806_10184_R1

open Filter Metric MeasureTheory OMA.S_arxiv_1806_10184
open scoped ENNReal NNReal Topology

/-- Uniform convergence on a compact set and a power-law mass bound for the
finite median graphs at every fixed range of positive diameters. -/
def H1 : Prop :=
  ∃ (K : Set ℝ) (v : ℝ → ℝ) (s C : ℝ≥0),
    IsCompact K ∧ K ⊆ Set.Icc 0 1 ∧ ContinuousOn v K ∧ 1 < s ∧ 0 < C ∧
    TendstoUniformlyOn (fun n x => median (terms x n)) v atTop K ∧
    ∀ r : ℝ≥0∞, 0 < r → ∀ᶠ n in atTop,
      ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
        μ ((fun x => (x, median (terms x n))) '' K)ᶜ = 0 ∧
        ∀ A : Set (ℝ × ℝ), r ≤ ediam A → ediam A ≤ 2 →
          μ A ≤ (C : ℝ≥0∞) * ediam A ^ (s : ℝ)

/-- Uniform graph approximation and weak compactness transfer the finite-scale
bounds to all small diameters, including diameter zero, on the limiting graph. -/
def H2 : Prop :=
  ∀ (K : Set ℝ) (u : ℕ → ℝ → ℝ) (v : ℝ → ℝ) (s C : ℝ≥0),
    IsCompact K → ContinuousOn v K → 0 < s →
    TendstoUniformlyOn u v atTop K →
    (∀ r : ℝ≥0∞, 0 < r → ∀ᶠ n in atTop,
      ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
        μ ((fun x => (x, u n x)) '' K)ᶜ = 0 ∧
        ∀ A : Set (ℝ × ℝ), r ≤ ediam A → ediam A ≤ 2 →
          μ A ≤ (C : ℝ≥0∞) * ediam A ^ (s : ℝ)) →
    ∃ μ : Measure (ℝ × ℝ), μ ((fun x => (x, v x)) '' K) = 1 ∧
      ∀ A : Set (ℝ × ℝ), ediam A ≤ 1 →
        μ A ≤ (C : ℝ≥0∞) * ediam A ^ (s : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1806_10184.main := by
  intro h1 h2
  obtain ⟨K, v, s, C, hK, hsub, hv, hs, hC, hlim, hfinite⟩ := h1
  obtain ⟨μ, hmass, hbound⟩ :=
    h2 K (fun n x => median (terms x n)) v s C hK hv (zero_lt_one.trans hs) hlim hfinite
  have hgraph : (fun x => (x, v x)) '' K ⊆ limitGraph := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hsub hx, hlim.tendsto_at hx⟩
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  have hCtop : (C : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  let ν := (C : ℝ≥0∞)⁻¹ • μ
  have hcompare : ν ≤ Measure.hausdorffMeasure (s : ℝ) := by
    refine Measure.le_hausdorffMeasure _ _ 1 zero_lt_one fun A hA => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact (mul_le_mul_right (hbound A hA) _).trans_eq (ENNReal.inv_mul_cancel_left hC0 hCtop)
  have hpos : 0 < Measure.hausdorffMeasure (s : ℝ) limitGraph := by
    have hmass' : ν ((fun x => (x, v x)) '' K) = (C : ℝ≥0∞)⁻¹ := by
      simp [ν, Measure.smul_apply, hmass]
    have hν : 0 < ν ((fun x => (x, v x)) '' K) := by
      rw [hmass']
      exact pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr hCtop)
    exact hν.trans_le ((Measure.le_iff'.mp hcompare _).trans (measure_mono hgraph))
  exact (by exact_mod_cast hs : (1 : ℝ≥0∞) < (s : ℝ≥0∞)).trans_le
    (le_dimH_of_hausdorffMeasure_ne_zero hpos.ne')

end OMA.R_arxiv_1806_10184_R1
