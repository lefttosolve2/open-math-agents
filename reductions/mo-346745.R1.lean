import OMAStatements.S_mo_346745
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

namespace OMA.R_mo_346745_R1

open Filter MeasureTheory OMA.S_mo_346745
open scoped Topology

/-- The spherical cutoffs represent square-integrable functions that converge in norm. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f : Lp ℂ 2 (volume : Measure (Space n))),
    ∃ F : ℕ → Lp ℂ 2 (volume : Measure (Space n)),
      Tendsto F atTop (𝓝 f) ∧ ∀ m, ∀ᵐ y ∂volume, F m y = partialInverse f m y

/-- On each bounded region, the large tail oscillations vanish in measure. -/
def H2 : Prop :=
  ∀ (n : ℕ) (f : Lp ℂ 2 (volume : Measure (Space n))) (R : ℕ) (ε : ℝ), 0 < ε →
    Tendsto (fun N : ℕ => volume {y : Space n | ‖y‖ ≤ (R : ℝ) ∧
      ∃ p ≥ N, ∃ q ≥ N, ε ≤ dist (partialInverse f p y) (partialInverse f q y)}) atTop (𝓝 0)

theorem ae_cauchy_of_local_oscillation (h : H2) (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure (Space n))) :
    ∀ᵐ y ∂volume, CauchySeq (fun m => partialInverse f m y) := by
  have hnull (R k : ℕ) : ∀ᵐ y : Space n ∂volume,
      ¬ (‖y‖ ≤ (R : ℝ) ∧ ∀ N : ℕ, ∃ p ≥ N, ∃ q ≥ N,
        1 / ((k : ℝ) + 1) ≤ dist (partialInverse f p y) (partialInverse f q y)) := by
    rw [ae_iff]
    simp only [not_not]
    apply le_antisymm _ bot_le
    refine ge_of_tendsto (h n f R (1 / ((k : ℝ) + 1)) (by positivity)) ?_
    exact Eventually.of_forall fun N => measure_mono fun y hy => ⟨hy.1, hy.2 N⟩
  filter_upwards [ae_all_iff.mpr fun R => ae_all_iff.mpr (hnull R)] with y hy
  obtain ⟨R, hR⟩ := exists_nat_ge ‖y‖
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  by_contra! hbad
  exact hy R k ⟨hR, fun N => by
    obtain ⟨p, hp, q, hq, hpq⟩ := hbad N
    exact ⟨p, hp, q, hq, hk.le.trans hpq⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_346745.main := by
  intro h₁ h₂ n f
  obtain ⟨F, hF, hrep⟩ := h₁ n f
  obtain ⟨u, hu, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  filter_upwards [hsub, ae_all_iff.mpr hrep, ae_cauchy_of_local_oscillation h₂ n f]
    with y hy hEq hCauchy
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hsub' : Tendsto (fun i => partialInverse f (u i) y) atTop (𝓝 (f y)) :=
    hy.congr fun i => hEq (u i)
  have hzf : z = f y := tendsto_nhds_unique (hz.comp hu.tendsto_atTop) hsub'
  simpa only [hzf] using hz

end OMA.R_mo_346745_R1
