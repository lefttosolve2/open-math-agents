import OMAStatements.S_mo_322052
import Mathlib.MeasureTheory.Measure.Haar.Unique
namespace OMAProof_mo_322052
open OMA.S_mo_322052 MeasureTheory Filter Topology
noncomputable section
variable {X : Type} {F : X → ℝ → ℝ → ℝ} {G K L : ℝ → ℝ} {M C : ℝ}

def excess (K : ℝ → ℝ) (D v : ℝ) := max (K v - D) 0
def clip (K G : ℝ → ℝ) (D t s : ℝ) := min (K (t-s)) D * G s

lemma high (hk : Measurable K) (hi : Integrable (excess K C)) (M : ℝ) :
    Tendsto (fun D => M * ∫ v, excess K D v) atTop (𝓝 0) := by
  have h : Tendsto (fun D => ∫ v, excess K D v) atTop (𝓝 (∫ _v : ℝ, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (excess K C) _ _ hi
    · exact Eventually.of_forall fun v => tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (K v)] with D hD
        exact (max_eq_right (sub_nonpos.mpr hD)).symm)
    · exact Eventually.of_forall fun D => (show Measurable (excess K D) by unfold excess; fun_prop).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop C] with D hD
      exact Eventually.of_forall fun v => by
        unfold excess
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le_max (sub_le_sub_left hD _) le_rfl
  simpa using h.const_mul M

lemma clipped (hk : Measurable K) (hg : Measurable G) (D t : ℝ) :
    Measurable (clip K G D t) := by unfold clip; fun_prop

lemma cabs (hn : ∀ v, 0 ≤ K v) (hg : ∀ s, 0 ≤ G s ∧ G s ≤ M) {D : ℝ} (hD : 0 ≤ D)
    (t s : ℝ) : ‖clip K G D t s‖ ≤ D * G s := by
  unfold clip
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_min (hn _) hD) (hg s).1)]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hg s).1

lemma low (hk : Measurable K) (hn : ∀ v, 0 ≤ K v) (ht : Tendsto K atTop (𝓝 0))
    (hg : Measurable G) (hi : Integrable G) (hb : ∀ s, 0 ≤ G s ∧ G s ≤ M) {D : ℝ}
    (hD : 0 ≤ D) : Tendsto (fun t => ∫ s, clip K G D t s) atTop (𝓝 0) := by
  have h : Tendsto (fun t => ∫ s, clip K G D t s) atTop (𝓝 (∫ _s : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => D * G s)
      (Eventually.of_forall fun t => (clipped hk hg D t).aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall (cabs hn hb hD t))
      (hi.const_mul D) (Eventually.of_forall fun s => ?_)
    have j : Tendsto (fun t : ℝ => t-s) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-s) tendsto_id
    simpa [clip, min_eq_left hD] using
      ((ht.comp j).min (tendsto_const_nhds (x := D))).mul_const (G s)
  simpa using h


lemma compare (hg : Measurable G) (hi : Integrable G) (hb : ∀ s, 0 ≤ G s ∧ G s ≤ M)
    (hk : Measurable K) (hn : ∀ v, 0 ≤ K v) (hhi : Integrable (excess K C))
    (hl : Integrable L) (hf : ∀ x t, Measurable (fun s => F x s (t-s)))
    (he : ∀ x s v, |F x s v - L s| ≤ K v * G s)
    {D : ℝ} (hD : 0 ≤ D) (hd : C ≤ D) (t : ℝ) (x : X) :
    Integrable (fun s => F x s (t-s)) ∧ |potential F t x - ∫ s, L s| ≤
      M * (∫ v, excess K D v) + ∫ s, clip K G D t s := by
  have hexc : Integrable (excess K D) := by
    apply hhi.mono' (show Measurable (excess K D) by unfold excess; fun_prop).aestronglyMeasurable
    filter_upwards with v
    unfold excess
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (sub_le_sub_left hd _) le_rfl
  have hc := (hi.const_mul D).mono' (clipped hk hg D t).aestronglyMeasurable
    (Eventually.of_forall (cabs hn hb hD t))
  have hm := (hexc.comp_sub_left t).const_mul M
  have major (s : ℝ) : ‖F x s (t-s) - L s‖ ≤ M * excess K D (t-s) + clip K G D t s := by
    rw [Real.norm_eq_abs]
    apply (he x s (t-s)).trans
    unfold excess clip
    by_cases h : K (t-s) ≤ D
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),mul_zero,zero_add]
    · rw [min_eq_right (le_of_not_ge h),max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
      linarith [mul_le_mul_of_nonneg_left (hb s).2 (sub_nonneg.mpr (le_of_not_ge h))]
  have hs : Integrable (fun s => F x s (t-s) - L s) :=
    (hm.add hc).mono' ((hf x t).aestronglyMeasurable.sub hl.aestronglyMeasurable)
      (Eventually.of_forall major)
  have hF : Integrable (fun s => F x s (t-s)) := by
    exact (hs.add hl).congr (Eventually.of_forall fun s => sub_add_cancel _ _)
  refine ⟨hF,?_⟩
  have h := norm_integral_le_of_norm_le (hm.add hc) (Eventually.of_forall major)
  rw [integral_add' hm hc,integral_const_mul,integral_sub_left_eq_self,Real.norm_eq_abs,
    integral_sub hF hl] at h
  exact h
end
end OMAProof_mo_322052
open MeasureTheory Filter Topology OMA.S_mo_322052 OMAProof_mo_322052

theorem OMA.solution : type_of% @OMA.S_mo_322052.main := by
  intro X F G K L M C _ hC hg hi hb hk hn ht hhi hl hf he
  have h {D : ℝ} (hd : 0 ≤ D) := OMAProof_mo_322052.compare hg hi hb hk hn hhi hl hf he hd
  refine ⟨fun t x => (h hC le_rfl t x).1,?_,?_⟩
  · intro t x
    have hm := norm_integral_le_of_norm_le (hi.const_mul C)
      (Eventually.of_forall (cabs hn hb hC t))
    rw [Real.norm_eq_abs,integral_const_mul] at hm
    have hle := (le_abs_self _).trans hm
    have q := (h hC le_rfl t x).2
    have p := abs_sub_abs_le_abs_sub (potential F t x) (∫ s, L s)
    change |potential F t x| ≤ |∫ s, L s| + M * (∫ v, excess K C v) + C * ∫ s, G s
    linarith
  · intro ε hε
    obtain ⟨D,hD,hd⟩ := (((high hk hhi M).eventually
      (gt_mem_nhds (half_pos hε))).and (eventually_ge_atTop C)).exists
    have hd' := hC.trans hd
    filter_upwards [(low hk hn ht hg hi hb hd').eventually (gt_mem_nhds (half_pos hε))] with t q x
    apply (h hd' hd t x).2.trans_lt
    exact (add_lt_add hD q).trans_eq (add_halves ε)



