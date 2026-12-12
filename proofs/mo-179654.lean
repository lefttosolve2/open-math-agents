import OMAStatements.S_mo_179654

/-!
Lozio
A weak heat subsolution can stay at its maximum and decrease later.
The time derivative changes by a jump. We verify its weak identity by
splitting the integral at the corner, without parabolic regularity.
-/

open MeasureTheory Set OMA.S_mo_179654

namespace Lozio

def profile (t : ℝ) : ℝ := min 0 (1 - t)
noncomputable def heatSlope (t : ℝ) : ℝ := if t ≤ 1 then 0 else -1

lemma profile_cont : Continuous profile := by
  unfold profile
  fun_prop

lemma space_test (c : ℝ) : WeakDeriv 1 (fun _ => c) (fun _ => 0) := by
  intro φ h h0 h1
  have hφ := h.continuous_deriv le_rfl
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => h.differentiable (by norm_num) x) (hφ.intervalIntegrable _ _),h0,h1]
  simp

lemma time_test : WeakDeriv 2 profile heatSlope := by
  intro φ h h0 h2
  have hp := h.continuous_deriv le_rfl
  have hL : Continuous (fun t => profile t * deriv φ t) := profile_cont.mul hp
  have hi : ∀ a b : ℝ, a ≤ b → ∀ c : ℝ,
      (∀ t ∈ Ioc a b, heatSlope t = c) →
      IntervalIntegrable (fun t => heatSlope t * φ t) volume a b := by
    intro a b hab c hc
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((continuous_const.mul h.continuous : Continuous (fun t => c * φ t)).integrableOn_Icc
      (a := a) (b := b)).mono_set Ioc_subset_Icc_self |>.congr_fun
        (fun t ht => by rw [hc t ht]; rfl) measurableSet_Ioc
  have hl (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : heatSlope t = 0 := if_pos ht.2
  have hr (t : ℝ) (ht : t ∈ Ioc (1:ℝ) 2) : heatSlope t = -1 := if_neg (not_le.mpr ht.1)
  have int1 := hi 0 1 (by norm_num) 0 hl
  have int2 := hi 1 2 (by norm_num) (-1) hr
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hL.intervalIntegrable 0 1) (hL.intervalIntegrable 1 2),
    ← intervalIntegral.integral_add_adjacent_intervals int1 int2]
  have parts (a b : ℝ) (hd : ∀ t ∈ Ioo (min a b) (max a b),
      HasDerivAt profile (heatSlope t) t) (hs : IntervalIntegrable heatSlope volume a b) :
      (∫ t in a..b, profile t * deriv φ t) =
        profile b * φ b - profile a * φ a - ∫ t in a..b, heatSlope t * φ t :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      profile_cont.continuousOn h.continuous.continuousOn hd
      (fun t _ => (h.differentiable (by norm_num) t).hasDerivAt) hs (hp.intervalIntegrable _ _)
  have hs : ∀ a b : ℝ, a ≤ b → ∀ c : ℝ, (∀ t ∈ Ioc a b, heatSlope t = c) →
      IntervalIntegrable heatSlope volume a b := by
    intro a b hab c hc
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((continuous_const : Continuous (fun _ : ℝ => c)).integrableOn_Icc
      (a := a) (b := b)).mono_set Ioc_subset_Icc_self |>.congr_fun
        (fun t ht => (hc t ht).symm) measurableSet_Ioc
  have dl : ∀ t ∈ Ioo (min (0:ℝ) 1) (max (0:ℝ) 1), HasDerivAt profile (heatSlope t) t := by
    intro t ht
    have ht' : t < 1 := by simpa using ht.2
    rw [show heatSlope t = 0 from if_pos ht'.le]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht'] with z hz
    exact min_eq_left (sub_nonneg.mpr (le_of_lt hz))
  have dr : ∀ t ∈ Ioo (min (1:ℝ) 2) (max (1:ℝ) 2), HasDerivAt profile (heatSlope t) t := by
    intro t ht
    have ht' : 1 < t := by norm_num at ht; exact ht.1
    rw [show heatSlope t = -1 from if_neg (not_le.mpr ht')]
    apply ((hasDerivAt_id' t).const_sub (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht'] with z hz
    exact min_eq_right (sub_nonpos.mpr (le_of_lt hz))
  rw [parts 0 1 dl (hs 0 1 (by norm_num) 0 hl),parts 1 2 dr (hs 1 2 (by norm_num) (-1) hr),
    h0,h2]
  ring

end Lozio

open Lozio in
theorem OMA.solution : type_of% @OMA.S_mo_179654.main := by
  let u : ℝ × ℝ → ℝ := fun z => profile z.1
  let f : ℝ × ℝ → ℝ := fun z => heatSlope z.1
  let μ : Measure (ℝ × ℝ) := volume.restrict (cylinder 2)
  have hopen : IsOpen (cylinder 2) := isOpen_Ioo.prod isOpen_Ioo
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    have hc : cylinder 2 ⊆ Icc (0:ℝ) 2 ×ˢ Icc (0:ℝ) 1 :=
      Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hc) (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hu : Continuous u := profile_cont.comp continuous_fst
  have hmu : MemLp u 2 μ := by
    apply MemLp.of_bound hu.aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
    have ht : z.1 < 2 := hz.1.2
    change ‖min (0:ℝ) (1-z.1)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · exact le_min (by norm_num) (by linarith)
    · exact (min_le_left _ _).trans (by norm_num)
  have hmf : MemLp f 2 μ := by
    have hm : Measurable f := by
      unfold f heatSlope
      exact Measurable.ite (measurableSet_le measurable_fst measurable_const)
        measurable_const measurable_const
    apply MemLp.of_bound hm.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall (fun z => by unfold f heatSlope; split <;> norm_num)
  refine ⟨2,u,(fun _ => 0),f,f,by norm_num,hu.continuousOn,?_,?_,?_⟩
  · refine ⟨hmu, MemLp.zero, hmf, hmf,?_,?_,?_⟩
    · exact Filter.Eventually.of_forall (fun z => by unfold f heatSlope; split <;> norm_num)
    · apply Filter.Eventually.of_forall
      intro t
      exact ⟨space_test (profile t),by simp only [sub_self]; exact space_test 0⟩
    · exact Filter.Eventually.of_forall (fun _ => time_test)
  · refine ⟨0,cylinder 1,isOpen_Ioo.prod isOpen_Ioo,
      ⟨(1/2,1/2),by norm_num [OMA.S_mo_179654.cylinder]⟩,?_,fun z _ => min_le_left _ _,?_⟩
    · exact Set.prod_mono (Ioo_subset_Ioo le_rfl (by norm_num)) (Set.Subset.rfl)
    · intro z hz
      exact min_eq_left (sub_nonneg.mpr (le_of_lt hz.1.2))
  · rintro ⟨c,hc⟩
    have hpoint (z : ℝ × ℝ) (hz : z ∈ cylinder 2) : u z = c := by
      by_contra hn
      let S := cylinder 2 ∩ u ⁻¹' ({c}ᶜ : Set ℝ)
      have hs : IsOpen S := hopen.inter (isClosed_singleton.isOpen_compl.preimage hu)
      have hpos := hs.measure_pos volume ⟨z,hz,hn⟩
      have hzero := ae_iff.mp ((ae_restrict_iff' hopen.measurableSet).mp hc)
      exact hpos.ne' (measure_mono_null (show S ⊆ {x | ¬ (x ∈ cylinder 2 → u x = c)} from
        fun x hx h => hx.2 (h hx.1)) hzero)
    have h1 := hpoint (1/2,1/2) (by norm_num [OMA.S_mo_179654.cylinder])
    have h2 := hpoint (3/2,1/2) (by norm_num [OMA.S_mo_179654.cylinder])
    norm_num [u,profile,min_def] at h1 h2
    linarith
