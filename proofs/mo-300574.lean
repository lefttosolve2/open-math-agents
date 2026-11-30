import OMAStatements.S_mo_300574
import Mathlib

namespace OMA.MO300574

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_300574

/-- Cesaro averages of a sequence. -/
noncomputable def avg (x : ℕ → ℝ) (n : ℕ) : ℝ := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, x i

lemma avg_add (x y : ℕ → ℝ) (n : ℕ) : avg (x + y) n = avg x n + avg y n := by
  simp [avg, Finset.sum_add_distrib, mul_add]

lemma avg_const (ε : ℝ) (n : ℕ) (hn : n ≠ 0) : avg (ε • (fun _ => (1:ℝ))) n = ε := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp [avg]
  field_simp

lemma integrable_id_unif : Integrable (fun x : ℝ => x) unif := by
  have : IntegrableOn (fun x : ℝ => x) (Set.Icc (-1/2 : ℝ) (1/2)) volume :=
    continuous_id.integrableOn_Icc
  exact this

lemma integral_id_unif : ∫ x, x ∂unif = 0 := by
  unfold unif
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num), integral_id]
  norm_num

lemma mp (i : ℕ) : MeasurePreserving (Function.eval i) cubeMeasure unif :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => unif) i

instance : IsProbabilityMeasure cubeMeasure := by
  unfold cubeMeasure; infer_instance

lemma slln : ∀ᵐ x ∂cubeMeasure, Tendsto (avg x) atTop (𝓝 0) := by
  have h := strong_law_ae (μ := cubeMeasure) (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) ?_ ?_ ?_
  · have e : ∫ ω : ℕ → ℝ, ω 0 ∂cubeMeasure = 0 := by
      rw [← integral_id_unif, ← (mp 0).map_eq]
      exact (integral_map (mp 0).measurable.aemeasurable
        measurable_id.aestronglyMeasurable).symm
    filter_upwards [h] with ω hω
    rw [e] at hω
    exact hω
  · have h1 : Integrable (fun x : ℝ => x) (Measure.map (Function.eval 0) cubeMeasure) := by
      rw [(mp 0).map_eq]; exact integrable_id_unif
    exact h1.comp_measurable (mp 0).measurable
  · intro i j hij
    have := iIndepFun_infinitePi (P := fun _ : ℕ => unif) (X := fun _ (x : ℝ) => x)
      (by fun_prop)
    exact this.indepFun hij
  · intro i
    refine ⟨(mp i).measurable.aemeasurable, (mp 0).measurable.aemeasurable, ?_⟩
    exact ((mp i).map_eq).trans ((mp 0).map_eq).symm

lemma cube_null : cubeMeasure (cube (1/2))ᶜ = 0 := by
  have : (cube (1/2))ᶜ ⊆ ⋃ n : ℕ, Function.eval n ⁻¹' (Set.Icc (-1/2 : ℝ) (1/2))ᶜ := by
    intro x hx
    simp only [cube, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall] at hx
    obtain ⟨n, hn⟩ := hx
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    simp only [Set.mem_preimage, Function.eval, Set.mem_compl_iff, Set.mem_Icc]
    intro h
    exact hn (abs_le.mpr ⟨by linarith [h.1], h.2⟩)
  refine measure_mono_null this (measure_iUnion_null (fun n => ?_))
  rw [(mp n).measure_preimage measurableSet_Icc.compl.nullMeasurableSet]
  simp [unif]

lemma cube_meas : MeasurableSet (cube (1/2)) := by
  have : cube (1/2) = ⋂ n : ℕ, Function.eval n ⁻¹' (Set.Icc (-1/2 : ℝ) (1/2)) := by
    ext x
    simp only [cube, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Function.eval,
      Set.mem_Icc]
    refine forall_congr' (fun n => ?_)
    rw [abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [this]
  exact MeasurableSet.iInter (fun n => (mp n).measurable measurableSet_Icc)

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_300574.main) := by
  intro h
  obtain ⟨t, ht, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.mp slln)
  set A : Set (ℕ → ℝ) := cube (1/2) ∩ tᶜ with hA
  have hAm : MeasurableSet A := cube_meas.inter htm.compl
  have hAc : Aᶜ ⊆ (cube (1/2))ᶜ ∪ t := by
    intro x hx
    by_contra hcon
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hcon
    exact hx ⟨hcon.1, hcon.2⟩
  have hA0 : cubeMeasure Aᶜ = 0 :=
    measure_mono_null hAc (measure_union_null cube_null ht0)
  have hApos : 0 < cubeMeasure A := by
    have h1 : cubeMeasure A = 1 := by
      have := prob_compl_eq_zero_iff (μ := cubeMeasure) hAm
      exact this.mp hA0
    rw [h1]; exact one_pos
  have hlim : ∀ x ∈ A, Tendsto (avg x) atTop (𝓝 0) := by
    intro x hx
    by_contra hcon
    exact hx.2 (ht hcon)
  obtain ⟨s, -, ε, hε, hu⟩ := h A A hAm hAm Set.inter_subset_left Set.inter_subset_left
    hApos hApos
  have key : ∀ u ∈ cube 1, Tendsto (avg (s + ε • u)) atTop (𝓝 0) := by
    intro u hu1
    obtain ⟨a, ha, b, hb, hab⟩ := hu u hu1
    rw [hab]
    have := (hlim a ha).add (hlim b hb)
    simp only [add_zero] at this
    refine this.congr (fun n => ?_)
    rw [avg_add]
  have k0 := key 0 (by intro n; simp)
  have k1 := key (fun _ => (1:ℝ)) (by intro n; simp)
  simp only [smul_zero, add_zero] at k0
  have k2 : Tendsto (fun n => avg (s + ε • (fun _ => (1:ℝ))) n - avg s n) atTop (𝓝 (0 - 0)) :=
    k1.sub k0
  have k3 : Tendsto (fun _ : ℕ => ε) atTop (𝓝 (0 - 0)) := by
    refine k2.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [avg_add, avg_const ε n hn]
    ring
  have := tendsto_nhds_unique k3 tendsto_const_nhds
  linarith

end OMA.MO300574

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300574.main) :=
  OMA.MO300574.disproof_aux
