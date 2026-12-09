import OMAStatements.S_mo_262941

namespace RectifiableProductProof
open OMA.S_mo_262941 MeasureTheory MeasureTheory.Measure Filter Topology Set Metric EMetric
open scoped ENNReal NNReal MeasureTheory

private lemma open_enlarge {X : Type} [MetricSpace X] (s : Set X) (k : ℕ)
    {r e : ℝ≥0} (he : 0 < e) (h : ediam s < (r : ℝ≥0∞)) :
    ∃ u : Set X, IsOpen u ∧ s ⊆ u ∧ ediam u ≤ r ∧ (ediam u)^k ≤ (ediam s)^k + e := by
  have hf := ne_top_of_lt (h.trans (ENNReal.coe_lt_top))
  let ed := (ediam s).toNNReal
  have hed : (ed : ℝ≥0∞) = ediam s := ENNReal.coe_toNNReal hf
  rw [← hed] at h
  have hsr : ed < r := by exact_mod_cast h
  have hc : ContinuousAt (fun t : ℝ≥0 => (ed+2*t)^k) 0 := by fun_prop
  have hbudget : ∀ᶠ t : ℝ≥0 in 𝓝 0, (ed+2*t)^k < ed^k+e :=
    hc.eventually_lt continuousAt_const (by simp [he])
  have hdiam : ∀ᶠ t : ℝ≥0 in 𝓝 0, ed+2*t < r :=
    (show ContinuousAt (fun t : ℝ≥0 => ed+2*t) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hsr)
  have hall : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, t ∈ Ioi 0 ∧ (ed+2*t)^k < ed^k+e ∧ ed+2*t < r :=
    Filter.Eventually.and self_mem_nhdsWithin ((hbudget.and hdiam).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,htp,ht⟩ := hall.exists
  have hg := ediam_thickening_le (s := s) t
  refine ⟨thickening t s, isOpen_thickening, self_subset_thickening (by exact_mod_cast htp) s,
    hg.trans ?_, (pow_le_pow_left' hg k).trans ?_⟩
  · rw [← hed]
    exact_mod_cast ht.2.le
  · rw [← hed]
    exact_mod_cast ht.1.le

private lemma open_cover {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} (hk : 0 < k) {s : Set X} (hs : μH[(k : ℝ)] s = 0) {r : ℝ≥0} (hr : 0 < r) :
    ∃ u : ℕ → Set X, (∀ j, IsOpen (u j)) ∧ s ⊆ ⋃ j, u j ∧
      (∀ j, ediam (u j) ≤ r) ∧ (∑' j, (ediam (u j))^k) ≤ r := by
  let b : ℝ≥0 := r / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbr : b < r := by dsimp [b]; exact div_lt_self hr (by norm_num)
  have hzero := (iSup₂_le_iff.mp (le_of_eq ((hausdorffMeasure_apply _ s).symm.trans hs)))
    (b : ℝ≥0∞) (by exact_mod_cast hb)
  have hlt := lt_of_le_of_lt hzero (show (0:ℝ≥0∞)<b by exact_mod_cast hb)
  simp only [iInf_lt_iff, ENNReal.rpow_natCast] at hlt
  obtain ⟨v,hsv,hv,hcost⟩ := hlt
  have hc : (∑' j, ediam (v j)^k) < (b:ℝ≥0∞) := by
    convert hcost using 1
    apply tsum_congr
    intro j
    rcases (v j).eq_empty_or_nonempty with hj|hj
    · simp [hj, hk.ne']
    · simp [hj]
  obtain ⟨e, hep, hsum⟩ := ENNReal.exists_pos_sum_of_countable
    (show (b:ℝ≥0∞) ≠ 0 by exact_mod_cast hb.ne') ℕ
  choose u hu hsub hd hsmall using fun j =>
    open_enlarge (v j) k (hep j) ((hv j).trans_lt (by exact_mod_cast hbr : (b:ℝ≥0∞) < r))
  refine ⟨u,hu,hsv.trans (iUnion_mono hsub),hd,?_⟩
  calc
    _ ≤ ∑' j, (ediam (v j)^k + (e j : ℝ≥0∞)) := ENNReal.tsum_le_tsum hsmall
    _ = _ := ENNReal.tsum_add
    _ ≤ (b:ℝ≥0∞)+b := add_le_add hc.le hsum.le
    _ = r := by exact_mod_cast (by dsimp [b]; rw [← two_mul]; exact mul_div_cancel₀ r (by norm_num) : b+b=r)

private lemma null_hull {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : ℕ} (hk : 0 < k) {s : Set X} (hs : μH[(k:ℝ)] s = 0) :
    ∃ U : ℕ → Set X, (∀ i, IsOpen (U i) ∧ s ⊆ U i) ∧ μH[(k:ℝ)] (⋂ i, U i) = 0 := by
  obtain ⟨r,-,hr,hr0⟩ := exists_seq_strictAnti_tendsto (0:ℝ≥0)
  choose u hu hsub hd hsum using fun i => open_cover hk hs (hr i)
  refine ⟨fun i => ⋃ j,u i j, fun i => ⟨isOpen_iUnion (hu i),hsub i⟩, ?_⟩
  have hlim : Tendsto (fun i => (r i : ℝ≥0∞)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_coe.tendsto (0:ℝ≥0)).comp hr0
  have hm := hausdorffMeasure_le_liminf_tsum (ι := fun _ : ℕ => ℕ) (k : ℝ)
    (⋂ i, ⋃ j,u i j) (fun i => (r i : ℝ≥0∞)) hlim u (.of_forall hd)
    (.of_forall fun i => iInter_subset _ i)
  simp only [ENNReal.rpow_natCast] at hm
  exact le_antisymm (hm.trans ((liminf_le_liminf (.of_forall hsum)).trans_eq hlim.liminf_eq)) bot_le

private lemma null_rect {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [Nonempty X] {k : ℕ} {E : Set X} (h : μH[(k:ℝ)] E = 0) : MeasureRect k E := by
  classical
  refine ⟨h ▸ ENNReal.zero_lt_top, ∅, ?_, by simpa using h⟩
  refine ⟨fun _ => ∅,fun _ _ => Classical.arbitrary X,fun _ => 0,fun _ => ⟨Bornology.isBounded_empty,?_⟩, by simp⟩
  exact (LipschitzWith.const _).lipschitzOnWith

private lemma rect_complement {E : Set (Coord 3)} (h : CountablyRect 2 E) :
    Eᶜ ∈ residual (Coord 3) := by
  obtain ⟨s,f,c,hh,rfl⟩ := h
  rw [compl_iUnion]
  apply (countable_iInter_mem).mpr
  intro j
  obtain ⟨g,hg,heq⟩ := (hh j).2.extend_pi
  let C := g '' closure (s j)
  have hc : IsCompact C := ((hh j).1.isCompact_closure.image hg.continuous)
  have hd : dimH C < Module.finrank ℝ (Coord 3) := by
    apply (hg.dimH_image_le _).trans_lt
    apply (dimH_mono (subset_univ _)).trans_lt
    norm_num [Coord, Real.dimH_univ_pi_fin]
  apply mem_of_superset (residual_of_dense_open hc.isClosed.isOpen_compl (dense_compl_of_dimH_lt_finrank hd))
  apply compl_subset_compl.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,subset_closure hx,(heq hx).symm⟩

private lemma counterset : ∃ E : Set (Coord 3), IsGδ E ∧ Dense E ∧
    μH[2] E = 0 ∧ μH[4] (E ×ˢ (univ : Set (Coord 3))) = 0 := by
  obtain ⟨D,hcnt,hD⟩ := TopologicalSpace.exists_countable_dense (Coord 3)
  have hn : μH[2] D = 0 := by
    apply hausdorffMeasure_of_dimH_lt (d := (2:ℝ≥0))
    rw [hcnt.dimH_zero]
    norm_num
  obtain ⟨U,hU,hU0⟩ := null_hull (k := 2) (by decide) hn
  let V := D ×ˢ (univ : Set (Coord 3))
  have hv : μH[4] V = 0 := by
    letI : Countable D := hcnt.to_subtype
    have he : V = ⋃ x : D, range (Prod.mk (x:Coord 3) : Coord 3 → _) := by
      ext ⟨x,y⟩
      constructor
      · rintro ⟨hx,_⟩
        exact mem_iUnion.mpr ⟨⟨x,hx⟩,y,rfl⟩
      · intro hx
        obtain ⟨d,z,hz⟩ := mem_iUnion.mp hx
        exact ⟨(congrArg Prod.fst hz) ▸ d.prop, trivial⟩
    rw [he]
    apply measure_iUnion_null
    intro x
    apply hausdorffMeasure_of_dimH_lt (d := (4:ℝ≥0))
    apply (LipschitzWith.prodMk_left (β := Coord 3) (x:Coord 3)).dimH_range_le.trans_lt
    norm_num [Coord,Real.dimH_univ_pi_fin]
  obtain ⟨G,hG,hG0⟩ := null_hull (k := 4) (by decide) hv
  let P (i m : ℕ) := {x : Coord 3 | ∀ y ∈ closedBall (0:Coord 3) (m:ℝ), (x,y) ∈ G i}
  have hP (i m : ℕ) : IsOpen (P i m) := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    have hsub : ({x}:Set (Coord 3)) ×ˢ closedBall (0:Coord 3) (m:ℝ) ⊆ G i := by
      rintro ⟨y,z⟩ ⟨rfl,hz⟩
      exact hx z hz
    obtain ⟨u,v,hu,_,hx',hv',hprod⟩ := generalized_tube_lemma (isCompact_singleton (x := x))
      (isCompact_closedBall _ _) (hG i).1 hsub
    exact ⟨u,fun w hw y hy => hprod ⟨hw,hv' hy⟩,hu,hx' (mem_singleton x)⟩
  let E := (⋂ i, U i) ∩ (⋂ i, ⋂ m, P i m)
  have hDE : D ⊆ E := fun x hx => ⟨mem_iInter.mpr fun i => (hU i).2 hx,
    mem_iInter.mpr fun i => mem_iInter.mpr fun _ _ _ => (hG i).2 ⟨hx,trivial⟩⟩
  refine ⟨E,(IsGδ.iInter_of_isOpen fun i => (hU i).1).inter
    (IsGδ.iInter fun i => IsGδ.iInter_of_isOpen (hP i)),hD.mono hDE,
    measure_mono_null inter_subset_left hU0, measure_mono_null ?_ hG0⟩
  rintro ⟨x,y⟩ ⟨hx,_⟩
  apply mem_iInter.mpr
  intro i
  obtain ⟨m,hm⟩ := exists_nat_ge (dist y (0:Coord 3))
  exact mem_iInter.mp (mem_iInter.mp hx.2 i) m y hm

private lemma adjoin_null {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {j : ℕ} {P Z : Set X} (hP : MeasureRect j P) (hZ : μH[(j:ℝ)] Z = 0) :
    MeasureRect j (P ∪ Z) := by
  obtain ⟨hf,K,hK,h₀⟩ := hP
  refine ⟨(measure_union_le _ _).trans_lt (by simpa [hZ] using hf),K,hK,?_⟩
  apply measure_mono_null (t := (P \ K) ∪ Z)
  · exact fun x hx => hx.1.elim (fun hp => Or.inl ⟨hp,hx.2⟩) Or.inr
  · exact measure_union_null h₀ hZ

private lemma enlarge_example {P : Set (Coord 3)} (hp : MeasurableSet P)
    (hp₂ : MeasureRect 2 P)
    (hprod : ∀ F : Set (Coord 3), MeasurableSet F → MeasureRect 2 F → MeasureRect 4 (P ×ˢ F)) :
    ∃ E : Set (Coord 3), P ⊆ E ∧ MeasurableSet E ∧ MeasureRect 2 E ∧
      (∀ F : Set (Coord 3), MeasurableSet F → MeasureRect 2 F → MeasureRect 4 (E ×ˢ F)) ∧
      ¬ CountablyRect 2 E := by
  obtain ⟨Z,hG,hD,hZ,hP⟩ := counterset
  refine ⟨P ∪ Z,subset_union_left,hp.union hG.measurableSet,
    adjoin_null hp₂ (by simpa using hZ),?_,?_⟩
  · intro F hf hF
    rw [union_prod]
    apply adjoin_null (hprod F hf hF)
    apply measure_mono_null (prod_mono_right (subset_univ F))
    simpa using hP
  · intro h
    have hr := inter_mem (mem_of_superset (residual_of_dense_Gδ hG hD) (subset_union_right (s := P)))
      (rect_complement h)
    obtain ⟨x,hx,hn⟩ := (dense_of_mem_residual hr).nonempty
    exact hn hx

end RectifiableProductProof

open OMA.S_mo_262941 RectifiableProductProof Set Filter MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262941.main) := by
  intro h
  obtain ⟨E,_,hm,h₂,hprod,hn⟩ := enlarge_example (P := ∅) MeasurableSet.empty
    (null_rect (measure_empty)) (fun F _ _ => null_rect (by simp))
  exact hn (h 2 3 2 3 (by decide) (by decide) (by decide) (by decide) E hm h₂ hprod)
