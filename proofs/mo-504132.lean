import OMAStatements.S_mo_504132

namespace OMA.X_mo_504132

open Set Filter Metric
open scoped Topology ENNReal

private theorem avoids_compact {X ι : Type*} [MetricSpace X]
    {l : Filter ι} {A : ι → Set X} {S K : Set X}
    (hS : IsClosed S) (hK : IsCompact K) (hKS : Disjoint K S)
    (hlim : ∀ x, Tendsto (fun i => infEDist x (A i)) l (𝓝 (infEDist x S))) :
    ∀ᶠ i in l, Disjoint K (A i) := by
  classical
  have hr (x : K) : ∃ r : ℝ≥0∞, 0 < r ∧ r < infEDist x.val S := by
    apply exists_between
    apply infEDist_pos_iff_notMem_closure.mpr
    rw [hS.closure_eq]
    exact disjoint_left.mp hKS x.property
  choose ρ hpos hless using hr
  obtain ⟨F, hF⟩ := hK.elim_nhds_subcover'
    (fun x hx => eball x (ρ ⟨x,hx⟩)) (fun x hx => eball_mem_nhds x (hpos ⟨x,hx⟩))
  have hEv : ∀ᶠ i in l, ∀ x ∈ F, ρ x < infEDist x.val (A i) :=
    (Filter.eventually_all_finset F).mpr fun x _ => (hlim x.val).eventually_const_lt (hless x)
  filter_upwards [hEv] with i hi
  refine disjoint_left.mpr fun z hz hzi => ?_
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (hF hz)
  exact (not_lt_of_ge (infEDist_le_edist_of_mem hzi)) (lt_trans (mem_eball'.mp hzx) (hi x hx))

private theorem proper_push (X Y ι : Type*) [MetricSpace X] [MetricSpace Y]
    (l : Filter ι) (A : ι → Set X) (S : Set X) (f : X → Y)
    (hS : IsClosed S) (hf : Continuous f)
    (hk : ∀ (y : Y) (r : ℝ≥0∞), r ≠ ∞ → IsCompact (f ⁻¹' closedEBall y r))
    (hlim : ∀ x, Tendsto (fun i => infEDist x (A i)) l (𝓝 (infEDist x S)))
    (y : Y) : Tendsto (fun i => infEDist y (closure (f '' A i))) l
      (𝓝 (infEDist y (closure (f '' S)))) := by
  simp only [infEDist_closure]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b, hab, hb⟩ := exists_between ha
    have hc : Disjoint (f ⁻¹' closedEBall y b) S := by
      apply disjoint_left.mpr
      intro x hx hxs
      exact not_le_of_gt hb
        ((infEDist_le_edist_of_mem (mem_image_of_mem f hxs)).trans (mem_closedEBall'.mp hx))
    have hB := hk y b (ne_top_of_lt hb)
    filter_upwards [avoids_compact hS hB hc hlim] with i hi
    apply lt_of_lt_of_le hab
    apply le_of_not_gt
    intro h
    obtain ⟨z, ⟨x, hxi, rfl⟩, hx⟩ := infEDist_lt_iff.mp h
    exact disjoint_left.mp hi (mem_closedEBall'.mpr hx.le) hxi
  · intro a ha
    obtain ⟨z, ⟨x, hxS, rfl⟩, hxy⟩ := infEDist_lt_iff.mp ha
    have hm : f ⁻¹' eball y a ∈ 𝓝 x :=
      hf.continuousAt.preimage_mem_nhds (isOpen_eball.mem_nhds (mem_eball'.mpr hxy))
    obtain ⟨δ, hδ, hsub⟩ := EMetric.mem_nhds_iff.mp hm
    have hlt : infEDist x S < δ := by simpa [infEDist_zero_of_mem hxS] using hδ
    filter_upwards [(hlim x).eventually_lt_const hlt] with i hi
    obtain ⟨w, hw, hclose⟩ := infEDist_lt_iff.mp hi
    have hw' := hsub (mem_eball'.mpr hclose)
    exact infEDist_lt_iff.mpr ⟨f w, mem_image_of_mem f hw, mem_eball'.mp hw'⟩

private def moving (n : ℕ) : Set ℝ := {0, (n:ℝ)+1}
private def squeeze (x : ℝ) : ℝ := max (1-x) 0

private theorem moving_limit (x : ℝ) :
    Tendsto (fun n : ℕ => infEDist x (moving n)) atTop (𝓝 (infEDist x {0})) := by
  have he : ∀ᶠ n : ℕ in atTop, infEDist x (moving n) = infEDist x {0} := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2*|x|)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hdist : dist x 0 ≤ dist x ((n : ℝ)+1) := by
      rw [Real.dist_eq, Real.dist_eq, sub_zero]
      have hx : x ≤ |x| := le_abs_self x
      have hneg : x - ((n : ℝ)+1) ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      linarith
    have hd : edist x 0 ≤ edist x ((n : ℝ)+1) := by
      rw [edist_dist, edist_dist]
      exact ENNReal.ofReal_le_ofReal hdist
    change infEDist x ({0} ∪ {((n : ℝ)+1)}) = _
    rw [infEDist_union, infEDist_singleton, infEDist_singleton, min_eq_left hd]
  exact tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)

private theorem not_push :
    ¬ ∀ y : ℝ, Tendsto (fun n : ℕ => infEDist y (closure (squeeze '' moving n)))
      atTop (𝓝 (infEDist y (closure (squeeze '' {0})))) := by
  intro h
  have h₀ := h 0
  have hzero (n : ℕ) : infEDist (0 : ℝ) (closure (squeeze '' moving n)) = 0 := by
    rw [infEDist_closure]
    apply infEDist_zero_of_mem
    refine ⟨(n:ℝ)+1, by simp [moving], ?_⟩
    unfold squeeze
    have hn : 0 ≤ (n : ℝ) := by positivity
    exact max_eq_right (by linarith)
  have hone : infEDist (0 : ℝ) (closure (squeeze '' {0})) = 1 := by
    rw [infEDist_closure, image_singleton, infEDist_singleton, edist_dist, Real.dist_eq]
    norm_num [squeeze]
  rw [hone] at h₀
  simp_rw [hzero] at h₀
  exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds : Tendsto
    (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)) h₀)

end OMA.X_mo_504132

open OMA.X_mo_504132 in
theorem OMA.solution : type_of% @OMA.S_mo_504132.main := by
  refine ⟨proper_push, ?_⟩
  refine ⟨squeeze, moving, {0}, ?_, ?_, isClosed_singleton, moving_limit, not_push⟩
  · exact (continuous_const.sub continuous_id).max continuous_const
  · intro n
    exact isClosed_singleton.union isClosed_singleton
