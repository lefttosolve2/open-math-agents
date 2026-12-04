import OMAStatements.S_mo_491776
import Mathlib

open MeasureTheory Filter Topology

namespace OMA.MO491776
end OMA.MO491776

theorem OMA.solution : type_of% @OMA.S_mo_491776.main := by
  intro Ω _ P _ η f F G hη hf hL2 hGm hGc hconv
  set ν : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1) with hν
  have h01 : (0:ℝ) ≤ 1 := zero_le_one
  -- projection onto [0,1]
  set pr : ℝ → ℝ := fun x => ((Set.projIcc 0 1 h01 x : Set.Icc (0:ℝ) 1) : ℝ) with hpr
  have hpr_cont : Continuous pr := continuous_subtype_val.comp continuous_projIcc
  have hpr_mem : ∀ x, pr x ∈ Set.Icc (0:ℝ) 1 := fun x => (Set.projIcc 0 1 h01 x).2
  have hpr_eq : ∀ x ∈ Set.Icc (0:ℝ) 1, pr x = x := by
    intro x hx
    simp [hpr, Set.projIcc_of_mem h01 hx]
  -- continuous modifications of the f i
  have hfc : ∀ i, Continuous fun x => f i (pr x) := by
    intro i
    obtain ⟨L, hLi⟩ := hf i
    exact hLi.continuousOn.comp_continuous hpr_cont hpr_mem
  set H : ℕ → Ω → ℝ → ℝ := fun k ω x => ∑ i ∈ Finset.range k, f i (pr x) * η i ω with hH
  have hHm : ∀ k, Measurable fun p : Ω × ℝ => H k p.1 p.2 := by
    intro k
    simp only [hH]
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact ((hfc i).measurable.comp measurable_snd).mul ((hη i).comp measurable_fst)
  have hHeq : ∀ k ω, ∀ x ∈ Set.Icc (0:ℝ) 1,
      H k ω x = ∑ i ∈ Finset.range k, f i x * η i ω := by
    intro k ω x hx
    simp [hH, hpr_eq x hx]
  -- a measurable full-measure set where G is continuous
  obtain ⟨Ω0, hΩ0ae, hΩ0m, hΩ0c⟩ := hGc.exists_measurable_mem
  set u : ℝ → Ω → ℝ := fun x => Ω0.indicator (fun ω => G ω (pr x)) with hu
  have hu_cont : ∀ ω, Continuous fun x => u x ω := by
    intro ω
    by_cases hω : ω ∈ Ω0
    · simp only [hu, Set.indicator_of_mem hω]
      exact (hΩ0c ω hω).comp_continuous hpr_cont hpr_mem
    · simp only [hu, Set.indicator_of_notMem hω]
      exact continuous_const
  have hu_meas : ∀ x, Measurable (u x) := by
    intro x
    exact (hGm (pr x) (hpr_mem x)).indicator hΩ0m
  have hum : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable hu_cont hu_meas
  have hGtm : Measurable fun p : Ω × ℝ => u p.2 p.1 := hum.comp measurable_swap
  set S : Set (Ω × ℝ) := {p | Tendsto (fun k => H k p.1 p.2) atTop (𝓝 (u p.2 p.1))} with hS
  have hSm : MeasurableSet S := measurableSet_tendsto_fun hHm hGtm
  -- for each x in [0,1], a.s. (ω, x) ∈ S
  have hx_ae : ∀ᵐ x ∂ν, ∀ᵐ ω ∂P, (ω, x) ∈ S := by
    refine ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => ?_)
    filter_upwards [hconv x hx, hΩ0ae] with ω h1 h2
    have e1 : (fun k => H k ω x) = fun k => ∑ i ∈ Finset.range k, f i x * η i ω := by
      funext k; exact hHeq k ω x hx
    have e2 : u x ω = G ω x := by
      simp [hu, Set.indicator_of_mem h2, hpr_eq x hx]
    show Tendsto (fun k => H k ω x) atTop (𝓝 (u x ω))
    rw [e1, e2]; exact h1
  have hω_ae : ∀ᵐ ω ∂P, ∀ᵐ x ∂ν, (ω, x) ∈ S :=
    (Measure.ae_ae_comm (μ := P) (ν := ν) (p := fun ω x => (ω, x) ∈ S) hSm).2 hx_ae
  filter_upwards [hω_ae, hL2] with ω hω hω2
  obtain ⟨hmem, htend⟩ := hω2
  refine ⟨fun x => u x ω, (hu_cont ω).continuousOn, ?_⟩
  -- L² convergence of H k ω to F ω
  have hcongr : ∀ k, eLpNorm (H k ω - F ω) 2 ν =
      eLpNorm (fun x => (∑ i ∈ Finset.range k, f i x * η i ω) - F ω x) 2 ν := by
    intro k
    apply eLpNorm_congr_ae
    refine ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => ?_)
    simp only [Pi.sub_apply]
    rw [hHeq k ω x hx]
  have htend' : Tendsto (fun k => eLpNorm (H k ω - F ω) 2 ν) atTop (𝓝 0) := by
    simp_rw [hcongr]; exact htend
  have hHk_meas : ∀ k, AEStronglyMeasurable (H k ω) ν := by
    intro k
    have : Measurable (H k ω) := (hHm k).comp (measurable_const.prodMk measurable_id)
    exact this.aestronglyMeasurable
  have hmeas : TendstoInMeasure ν (fun k => H k ω) atTop (F ω) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hHk_meas hmem.1 htend'
  obtain ⟨ns, hns, hns_ae⟩ := hmeas.exists_seq_tendsto_ae
  filter_upwards [hns_ae, hω] with x hx1 hx2
  have hx3 : Tendsto (fun i => H (ns i) ω x) atTop (𝓝 (u x ω)) :=
    hx2.comp hns.tendsto_atTop
  exact tendsto_nhds_unique hx1 hx3
