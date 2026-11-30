import OMAStatements.S_mo_283083

namespace JumpAux

open OMA.S_mo_283083 MeasureTheory Set Function
open scoped NNReal ENNReal BigOperators

variable {S : Type*}

lemma measurable_atTime [MeasurableSpace S] (t : ℝ≥0) : Measurable (atTime (S := S) t) :=
  (measurable_pi_apply t).comp measurable_subtype_coe

lemma measurable_shift [MeasurableSpace S] (t : ℝ≥0) : Measurable (shift (S := S) t) := by
  apply Measurable.subtype_mk
  exact measurable_pi_lambda _ (fun s => measurable_atTime (t + s))

lemma past_eval [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] {s t : ℝ≥0} (hs : s ≤ t) (D : Set S) :
    MeasurableSet[Past t] (atTime s ⁻¹' D) := by
  apply (show MeasurableSpace.comap (atTime s) inferInstance ≤ Past t from
    le_iSup (fun u : Iic t => MeasurableSpace.comap (atTime (S := S) u) inferInstance) ⟨s, hs⟩)
  exact ⟨D, D.to_countable.measurableSet, rfl⟩

lemma past_le [MeasurableSpace S] (t : ℝ≥0) :
    Past (S := S) t ≤ (inferInstance : MeasurableSpace (Path S)) :=
  iSup_le fun u => (measurable_atTime (S := S) u).comap_le

noncomputable def ratTime (q : ℚ) : ℝ≥0 := Real.toNNReal (q : ℝ)

lemma hits_rational (D : Set S) :
    Hits D = ⋃ q : ℚ, atTime (ratTime q) ⁻¹' D := by
  ext w
  simp only [Hits, mem_ofPred_eq, mem_iUnion, mem_preimage]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨e, he, h⟩ := w.2 t
    have het : (t : ℝ) < (t : ℝ) + (e : ℝ) := by exact lt_add_of_pos_right _ he
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn het
    have hq₀ : (0 : ℝ) ≤ (q : ℝ) := t.2.trans hq₁.le
    have hq_coe : (ratTime q : ℝ) = q := Real.coe_toNNReal _ hq₀
    have htle : t ≤ ratTime q := by exact_mod_cast (show (t : ℝ) ≤ (ratTime q : ℝ) by rw [hq_coe]; exact hq₁.le)
    have hd : ratTime q - t < e := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_sub htle, hq_coe]
      linarith
    have ht' := h _ hd
    rw [add_tsub_cancel_of_le htle] at ht'
    exact ⟨q, by simpa only [atTime, ht'] using ht⟩
  · rintro ⟨q, hq⟩
    exact ⟨ratTime q, hq⟩

lemma measurable_hits [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (D : Set S) : MeasurableSet (Hits D) := by
  rw [hits_rational]
  exact MeasurableSet.iUnion fun q => (measurable_atTime (ratTime q)) D.to_countable.measurableSet

lemma after_subset (t : ℝ≥0) (D : Set S) : shift t ⁻¹' Hits D ⊆ Hits D := by
  rintro w ⟨s, hs⟩
  exact ⟨t + s, hs⟩

lemma conditional_bound [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (Q : S → ProbabilityMeasure (Path S)) (hQ : IsJumpMarkov Q)
    (x : S) (t : ℝ≥0) (A : Set (Path S)) (hA : MeasurableSet[Past t] A)
    (D E : Set S) (hAD : A ⊆ atTime t ⁻¹' D) (m : ℝ≥0∞)
    (hbound : ∀ y ∈ D, m ≤ (Q y : Measure (Path S)) (Hits E)) :
    m * (Q x : Measure (Path S)) A ≤
      (Q x : Measure (Path S)) (A ∩ shift t ⁻¹' Hits E) := by
  let U : S → Set (Path S) := fun y => A ∩ {w | atTime t w = y}
  have hpart : ⋃ y, U y = A := by
    ext w
    simp only [U, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨_, hw, _⟩ => hw, fun hw => ⟨atTime t w, hw, rfl⟩⟩
  have hdisj : Pairwise (Disjoint on U) := by
    intro y z hyz
    refine disjoint_left.mpr ?_
    intro w hy hz
    exact hyz (hy.2.symm.trans hz.2)
  have hmeas (y : S) : MeasurableSet (U y) :=
    (past_le t _ hA).inter ((measurable_atTime t) (measurableSet_singleton y))
  have hsum := measure_iUnion (μ := (Q x : Measure (Path S))) hdisj hmeas
  rw [hpart] at hsum
  rw [hsum, ← ENNReal.tsum_mul_left, hQ.2.2 x t A _ hA (measurable_hits E)]
  apply ENNReal.tsum_le_tsum
  intro y
  by_cases hy : y ∈ D
  · rw [mul_comm m]
    gcongr
    exact hbound y hy
  · have hzero : U y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hy (hw.2 ▸ hAD hw.1)
    change m * (Q x : Measure (Path S)) (U y) ≤
      (Q x : Measure (Path S)) (U y) * (Q y : Measure (Path S)) (Hits E)
    simp [hzero]

def firstIn (D : Set S) (F : Finset ℝ≥0) (t : ℝ≥0) : Set (Path S) :=
  (atTime t ⁻¹' D) ∩ ⋂ s : {s : ℝ≥0 // s ∈ F ∧ s < t}, (atTime s.1 ⁻¹' D)ᶜ

lemma measurable_firstIn [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (D : Set S) (F : Finset ℝ≥0) (t : ℝ≥0) :
    MeasurableSet[Past t] (firstIn D F t) := by
  have : Finite {s : ℝ≥0 // s ∈ F ∧ s < t} :=
    (F.finite_toSet.subset fun _ h => h.1).to_subtype
  exact (past_eval le_rfl D).inter (MeasurableSet.iInter fun s => (past_eval s.2.2.le D).compl)

lemma firstIn_disjoint (D : Set S) (F : Finset ℝ≥0) :
    (F : Set ℝ≥0).PairwiseDisjoint (firstIn D F) := by
  intro s hs t ht hst
  apply disjoint_left.mpr
  intro w hwₛ hwₜ
  rcases lt_or_gt_of_ne hst with h | h
  · exact (mem_iInter.mp hwₜ.2 ⟨s, hs, h⟩) hwₛ.1
  · exact (mem_iInter.mp hwₛ.2 ⟨t, ht, h⟩) hwₜ.1

lemma firstIn_union (D : Set S) (F : Finset ℝ≥0) :
    (⋃ t ∈ F, firstIn D F t) = ⋃ t ∈ F, atTime t ⁻¹' D := by
  classical
  ext w
  simp only [mem_iUnion, mem_preimage]
  constructor
  · rintro ⟨t, ht, hw⟩
    exact ⟨t, ht, hw.1⟩
  · rintro ⟨t, ht, hw⟩
    let G := F.filter fun s => atTime s w ∈ D
    have hG : G.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, hw⟩⟩
    refine ⟨G.min' hG, (Finset.mem_filter.mp (G.min'_mem hG)).1, ?_⟩
    refine ⟨(Finset.mem_filter.mp (G.min'_mem hG)).2, mem_iInter.mpr ?_⟩
    intro s hs
    exact s.2.2.not_ge (G.min'_le _ (Finset.mem_filter.mpr ⟨s.2.1, hs⟩))

lemma finite_bound [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (Q : S → ProbabilityMeasure (Path S)) (hQ : IsJumpMarkov Q)
    (x : S) (D E : Set S) (m : ℝ≥0∞)
    (hlow : ∀ y ∈ D, m ≤ (Q y : Measure (Path S)) (Hits E))
    (F : Finset ℝ≥0) :
    m * (Q x : Measure (Path S)) (⋃ t ∈ F, atTime t ⁻¹' D) ≤
      (Q x : Measure (Path S)) (Hits E) := by
  let μ := (Q x : Measure (Path S))
  let U := firstIn D F
  let V (t : ℝ≥0) := U t ∩ shift t ⁻¹' Hits E
  have hdisj := firstIn_disjoint D F
  have hm (t : ℝ≥0) : MeasurableSet (U t) := past_le t _ (measurable_firstIn D F t)
  have hm' (t : ℝ≥0) : MeasurableSet (V t) :=
    (hm t).inter ((measurable_shift t) (measurable_hits E))
  change m * μ (⋃ t ∈ F, atTime t ⁻¹' D) ≤ μ (Hits E)
  rw [← firstIn_union, measure_biUnion_finset hdisj (fun t _ => hm t), Finset.mul_sum]
  calc
    (∑ t ∈ F, m * μ (U t)) ≤ ∑ t ∈ F, μ (V t) :=
      Finset.sum_le_sum fun t _ =>
        conditional_bound Q hQ x t (U t) (measurable_firstIn D F t) D E inter_subset_left m hlow
    _ = μ (⋃ t ∈ F, V t) := by
      symm
      apply measure_biUnion_finset _ (fun t _ => hm' t)
      exact fun i hi j hj hne => (hdisj hi hj hne).mono inter_subset_left inter_subset_left
    _ ≤ μ (Hits E) := by
      apply measure_mono
      intro w hw
      simp only [mem_iUnion] at hw
      obtain ⟨t, _, hw⟩ := hw
      exact after_subset t E hw.2

lemma hitting_bound [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (Q : S → ProbabilityMeasure (Path S)) (hQ : IsJumpMarkov Q)
    (x : S) (D E : Set S) (m : ℝ≥0∞)
    (hlow : ∀ y ∈ D, m ≤ (Q y : Measure (Path S)) (Hits E)) :
    m * (Q x : Measure (Path S)) (Hits D) ≤ (Q x : Measure (Path S)) (Hits E) := by
  classical
  let U (F : Finset ℚ) := ⋃ q ∈ F, atTime (ratTime q) ⁻¹' D
  have hU : Monotone U := by
    intro F G hFG
    exact biUnion_mono (fun _ h => hFG h) (fun _ _ => Subset.rfl)
  have hcover : Hits D = ⋃ F, U F := by
    rw [hits_rational]
    ext w
    simp only [U, mem_iUnion, mem_preimage]
    exact ⟨fun ⟨q, hq⟩ => ⟨{q}, q, by simp, hq⟩, fun ⟨_, q, _, hq⟩ => ⟨q, hq⟩⟩
  rw [hcover, hU.directed_le.measure_iUnion, ENNReal.mul_iSup]
  apply iSup_le
  intro F
  have heq : U F = ⋃ t ∈ F.image ratTime, atTime t ⁻¹' D := by
    ext w
    simp only [U, mem_iUnion, mem_preimage, Finset.mem_image]
    exact ⟨fun ⟨q, hq, hw⟩ => ⟨ratTime q, ⟨q, hq, rfl⟩, hw⟩,
      fun ⟨_, ⟨q, hq, rfl⟩, hw⟩ => ⟨q, hq, hw⟩⟩
  rw [heq]
  exact finite_bound Q hQ x D E m hlow _

lemma min_is_one [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (Q : S → ProbabilityMeasure (Path S)) (hQ : IsJumpMarkov Q)
    (c zero : S) (hpos : 0 < (Q c : Measure (Path S)) (Hits {zero}))
    (hmin : ∀ x, (Q c : Measure (Path S)) (Hits {zero}) ≤
      (Q x : Measure (Path S)) (Hits {zero})) :
    (Q c : Measure (Path S)) (Hits {zero}) = 1 := by
  let μ := (Q c : Measure (Path S))
  let H := Hits ({zero} : Set S)
  have hq : ∃ q : ℚ, 0 < μ (atTime (ratTime q) ⁻¹' ({zero} : Set S)) := by
    by_contra! h
    apply hpos.ne'
    rw [hits_rational]
    exact measure_iUnion_null fun q => le_antisymm (h q) bot_le
  obtain ⟨q, hq⟩ := hq
  let t := ratTime q
  let B := atTime t ⁻¹' ({zero} : Set S)
  have hB : MeasurableSet B := measurable_atTime t (measurableSet_singleton _)
  have hB' : MeasurableSet[Past t] B := past_eval le_rfl _
  have hBH : B ⊆ H := fun _ hw => ⟨t, hw⟩
  let A := Bᶜ ∩ shift t ⁻¹' H
  have hA : MeasurableSet A := hB.compl.inter ((measurable_shift t) (measurable_hits _))
  have hAH : A ⊆ H := inter_subset_right.trans (after_subset _ _)
  have hdisj : Disjoint B A := disjoint_compl_right.mono_right inter_subset_left
  have hBound : μ H * μ Bᶜ ≤ μ A :=
    conditional_bound Q hQ c t Bᶜ hB'.compl univ {zero} (subset_univ _) (μ H)
      (fun y _ => hmin y)
  have hineq : μ B + μ H * μ Bᶜ ≤ μ H := by
    calc
      _ ≤ μ B + μ A := add_le_add_right hBound _
      _ = μ (B ∪ A) := (measure_union hdisj hA).symm
      _ ≤ μ H := measure_mono (union_subset hBH hAH)
  have hsum : μ B + μ Bᶜ = 1 := (measure_add_measure_compl hB).trans (measure_univ)
  have hfinite (Y : Set (Path S)) : μ Y ≠ ∞ := measure_ne_top _ _
  have hsum' := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (hfinite _) (hfinite _), ENNReal.toReal_one] at hsum'
  have hineq' := ENNReal.toReal_mono (hfinite H) hineq
  rw [ENNReal.toReal_add (hfinite _) (ENNReal.mul_ne_top (hfinite _) (hfinite _)),
    ENNReal.toReal_mul] at hineq'
  have hq' : 0 < (μ B).toReal := ENNReal.toReal_pos hq.ne' (hfinite _)
  have hupper : (μ H).toReal ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hreal : (μ H).toReal = 1 := by
    by_contra! h
    have hlt : 0 < 1 - (μ H).toReal := sub_pos.mpr (lt_of_le_of_ne hupper h)
    have hmul := congrArg (fun a : ℝ => (μ H).toReal * a) hsum'
    nlinarith only [mul_pos hq' hlt, hmul, hineq']
  exact (ENNReal.toReal_eq_toReal_iff' (hfinite _) ENNReal.one_ne_top).mp
    (hreal.trans ENNReal.toReal_one.symm)

end JumpAux

open OMA.S_mo_283083 JumpAux MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_283083.main := by
  intro S _ _ _ zero Q C hzero hQ _ hC hpos
  let H := Hits ({zero} : Set S)
  let u (x : S) := (Q x : Measure (Path S)) H
  obtain ⟨c, hc, hmin⟩ := C.exists_min_image u ⟨zero, hzero⟩
  have hglobal (x : S) : u c ≤ u x := by
    by_cases hx : x ∈ C
    · exact hmin x hx
    · have h := hitting_bound Q hQ x (↑C : Set S) {zero} (u c) hmin
      simpa only [hC x hx, mul_one] using h
  have hcOne := min_is_one Q hQ c zero (hpos c hc) hglobal
  intro x
  apply le_antisymm prob_le_one
  exact hcOne ▸ hglobal x
