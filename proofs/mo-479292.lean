import OMAStatements.S_mo_479292
import Mathlib

namespace OMA.X_mo_479292

open OMA.S_mo_479292 MeasureTheory Filter Set
open scoped Topology

lemma singleton_porous {α : ℝ} (hα : 0 < α) :
    DirPorous α ({0} : Set UnitAddCircle) := by
  have hz : Tendsto (fun x : ℝ => x ^ α) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using
      (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto
  have he := hz.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), ?_⟩
  intro θ hθ ε hε hε'
  have hθ' : θ = 0 := mem_singleton_iff.mp hθ
  subst θ
  have hsmall : ε < 1 / 2 := hε'.trans_le (min_le_right _ _)
  have hpow : ε ^ α < 1 / 4 := hδ' (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
    exact hε'.trans_le (min_le_left _ _))
  refine ⟨ε / 2, ε / 2 + 1 / 4, by linarith, by linarith, by linarith, ?_, ?_⟩
  · apply disjoint_left.mpr
    rintro _ ⟨t, ht, rfl⟩ h
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : t < 1 := by linarith [ht.2]
    have hh := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ))
      (show t ∈ Ico 0 1 from ⟨ht0.le, ht1⟩)).mp (mem_singleton_iff.mp h)
    linarith
  · have hm : ((ε / 2 : ℝ) : UnitAddCircle) ∈ arc (ε / 2) (ε / 2 + 1 / 4) :=
      ⟨ε / 2, ⟨le_rfl, by linarith⟩, rfl⟩
    refine (Metric.infDist_le_dist_of_mem hm).trans ?_
    rw [dist_zero_left, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
      (by rw [abs_of_pos (by linarith : 0 < ε / 2), abs_one]; linarith),
      abs_of_pos (by linarith : 0 < ε / 2)]
    linarith

end OMA.X_mo_479292

open OMA.S_mo_479292 OMA.X_mo_479292 MeasureTheory Filter
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479292.main) := by
  rintro ⟨α, hα, _, φ, _, hφ, h⟩
  let μ := Measure.dirac (0 : UnitAddCircle)
  let E := ({0} : Set UnitAddCircle)
  have hμ : μ Eᶜ = 0 :=
    by simp [μ, E, Measure.dirac_apply]
  obtain ⟨C, hC⟩ := h μ inferInstance E isClosed_singleton (singleton_porous hα) hμ
  have hconst : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ C * φ n := by
    filter_upwards [hC] with n hn
    simpa [μ, integral_dirac, fourier_eval_zero] using hn
  have hzero : Tendsto (fun n => C * φ n) atTop (𝓝 0) := by
    simpa using hφ.const_mul C
  exact (not_le_of_gt zero_lt_one) (ge_of_tendsto hzero hconst)
