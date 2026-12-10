import OMAStatements.S_mo_327324

-- Reduction mo-327324.R1 of Cups in strictly convex domain (peeling a potato)
-- Credit: @para1lel
-- Source: https://mathoverflow.net/questions/327324 (Lukasz Kosinski)
-- The octahedron witness in H3 is due to @saphitv (desk notes #706639–#706652).

namespace OMA.R_mo_327324_R1

open Set Metric MeasureTheory OMA.S_mo_327324

/-- A strictly convex body's boundary admits almost-everywhere coverage by disjoint halfspace
traces, with every defining halfspace avoiding the prescribed compact subset. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ D : Set (Space n), D.Nonempty → IsOpen D →
    Bornology.IsBounded D → Convex ℝ D → StrictConvex ℝ (closure D) →
    ∀ K : Set (Space n), IsCompact K → K ⊆ D →
      ∃ (I : Set ℕ) (l : ℕ → Space n →L[ℝ] ℝ) (t : ℕ → ℝ),
        (∀ i ∈ I, l i ≠ 0 ∧ (∀ x ∈ K, l i x ≤ t i) ∧
          (frontier D ∩ {x | t i < l i x}).Nonempty) ∧
        I.PairwiseDisjoint (fun i => frontier D ∩ {x | t i < l i x}) ∧
        Measure.hausdorffMeasure ((n : ℝ) - 1)
          (frontier D \ ⋃ i ∈ I, {x | t i < l i x}) = 0

/-- The boundary of a bounded open convex body has finite surface measure. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ D : Set (Space n), D.Nonempty → IsOpen D →
    Bornology.IsBounded D → Convex ℝ D →
    Measure.hausdorffMeasure ((n : ℝ) - 1) (frontier D) < ⊤

/-- The open unit octahedron does not admit peeling. -/
def H3 : Prop :=
  ¬ CanPeel {x : Space 3 | ∑ i, |x i| < 1}

private theorem halfspace_isCup {n : ℕ} {D : Set (Space n)} (hD : Convex ℝ D)
    (l : Space n →L[ℝ] ℝ) (t : ℝ) (hl : l ≠ 0)
    (hne : (closure D ∩ {x | t < l x}).Nonempty) :
    IsCup D (closure D ∩ {x | t < l x}) := by
  obtain ⟨x, hx, htx⟩ := hne
  let A := closure D ∩ {x | t < l x}
  let B := closure D ∩ {x | l x ≠ t}
  have hAB : A ⊆ B := fun _ h => ⟨h.1, h.2.ne'⟩
  have hA : IsPreconnected A :=
    (hD.closure.inter (convex_halfSpace_gt l.toLinearMap.isLinear t)).isPreconnected
  refine ⟨l, t, x, hl, hx, htx.ne', (hA.subset_connectedComponentIn ⟨hx, htx⟩ hAB).antisymm ?_⟩
  intro y hy
  have hyB := connectedComponentIn_subset B x hy
  refine ⟨hyB.1, ?_⟩
  change t < l y
  by_contra! hyt
  have hconv := (isPreconnected_connectedComponentIn (F := B) (x := x)).image l l.continuous.continuousOn
  have hinterval := hconv.ordConnected.out (mem_image_of_mem l hy)
    (mem_image_of_mem l (mem_connectedComponentIn (hAB ⟨hx, htx⟩)))
  obtain ⟨z, hz, heq⟩ := hinterval ⟨hyt, htx.le⟩
  exact (connectedComponentIn_subset B x hz).2 heq

/-- Two caps missing one common point intersect only if their boundary traces intersect.
If a point lies in both cuts, maximize the first functional over the closed region where
neither functional decreases. An interior maximizer could move further away from the common
excluded point, strictly increasing both functionals. -/
theorem disjoint_solid_of_disjoint_traces {n : ℕ} {D : Set (Space n)}
    (hopen : IsOpen D) (hcompact : IsCompact (closure D))
    {p : Space n} {l m : Space n →L[ℝ] ℝ} {a b : ℝ} (hp₁ : l p ≤ a) (hp₂ : m p ≤ b)
    (htrace : Disjoint (frontier D ∩ {x | a < l x}) (frontier D ∩ {x | b < m x})) :
    Disjoint (closure D ∩ {x | a < l x}) (closure D ∩ {x | b < m x}) := by
  refine disjoint_left.mpr fun x hx₁ hx₂ => ?_
  let S := (closure D ∩ {y | l x ≤ l y}) ∩ {y | m x ≤ m y}
  have hS : IsCompact S := hcompact.of_isClosed_subset
    ((isClosed_closure.inter (isClosed_le continuous_const l.continuous)).inter
      (isClosed_le continuous_const m.continuous)) fun _ h => h.1.1
  have hSne : S.Nonempty := ⟨x, ⟨hx₁.1, show l x ≤ l x from le_rfl⟩,
    show m x ≤ m x from le_rfl⟩
  obtain ⟨y, hy, hmax⟩ := hS.exists_isMaxOn hSne l.continuous.continuousOn
  have hyD : y ∉ D := by
    intro hyD
    have hpre : IsOpen ((fun r : ℝ => y + r • (x - p)) ⁻¹' D) := hopen.preimage (by fun_prop)
    have hzero : 0 ∈ (fun r : ℝ => y + r • (x - p)) ⁻¹' D := by simpa using hyD
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hpre 0 hzero
    have hr' : 0 < r / 2 := half_pos hr
    have hs : y + (r / 2) • (x - p) ∈ D := hball (by
      simp only [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr']
      exact half_lt_self hr)
    have hinc₁ : l y < l (y + (r / 2) • (x - p)) := by
      simp only [map_add, map_smul, map_sub, smul_eq_mul]
      have hx : a < l x := hx₁.2
      linarith [mul_pos hr' (sub_pos.mpr (hp₁.trans_lt hx))]
    have hinc₂ : m y < m (y + (r / 2) • (x - p)) := by
      simp only [map_add, map_smul, map_sub, smul_eq_mul]
      have hx : b < m x := hx₂.2
      linarith [mul_pos hr' (sub_pos.mpr (hp₂.trans_lt hx))]
    exact hinc₁.not_ge (hmax ⟨⟨subset_closure hs, hy.1.2.trans hinc₁.le⟩,
      hy.2.trans hinc₂.le⟩)
  have hyF : y ∈ frontier D := by
    rw [frontier, hopen.interior_eq]
    exact ⟨hy.1.1, hyD⟩
  have hy₁ : y ∈ {x | a < l x} := (show a < l x from hx₁.2).trans_le hy.1.2
  have hy₂ : y ∈ {x | b < m x} := (show b < m x from hx₂.2).trans_le hy.2
  exact disjoint_left.mp htrace ⟨hyF, hy₁⟩ ⟨hyF, hy₂⟩

private theorem finite_trace_cover {n : ℕ} {D : Set (Space n)}
    (hf : Measure.hausdorffMeasure ((n : ℝ) - 1) (frontier D) < ⊤)
    {I : Set ℕ} {l : ℕ → Space n →L[ℝ] ℝ} {t : ℕ → ℝ}
    (hfull : Measure.hausdorffMeasure ((n : ℝ) - 1)
      (frontier D \ ⋃ i ∈ I, {x | t i < l i x}) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Finset ℕ, (J : Set ℕ) ⊆ I ∧ Measure.hausdorffMeasure ((n : ℝ) - 1)
      (frontier D \ ⋃ i ∈ J, {x | t i < l i x}) < ENNReal.ofReal ε := by
  classical
  let U (i : ℕ) : Set (Space n) := if i ∈ I then {x | t i < l i x} else ∅
  let R (k : ℕ) := frontier D \ accumulate U k
  let μ := Measure.hausdorffMeasure ((n : ℝ) - 1) (X := Space n)
  have hmeas (i : ℕ) : MeasurableSet (U i) := by
    by_cases hi : i ∈ I
    · simpa only [U, if_pos hi] using (isOpen_lt continuous_const (l i).continuous).measurableSet
    · simp [U, hi]
  have hm (k : ℕ) : NullMeasurableSet (R k) μ := by
    refine (isClosed_frontier.measurableSet.diff ?_).nullMeasurableSet
    rw [accumulate_def]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hmeas i
  have ha : Antitone R := fun _ _ h => sdiff_subset_sdiff_right (accumulate_subset_accumulate h)
  have hlim := tendsto_measure_iInter_atTop hm ha
    ⟨0, ((measure_mono sdiff_subset).trans_lt hf).ne⟩
  have hR : (⋂ k, R k) = frontier D \ ⋃ i ∈ I, {x | t i < l i x} := by
    calc
      (⋂ k, R k) = frontier D \ ⋃ i, U i := by
        rw [show (⋂ k, R k) = frontier D \ ⋃ k, accumulate U k by
          simp only [R, sdiff_iUnion]]
        rw [iUnion_accumulate]
      _ = _ := by
        congr 1
        ext x
        simp only [mem_iUnion]
        exact exists_congr fun i => by by_cases hi : i ∈ I <;> simp [U, hi]
  rw [hR, hfull] at hlim
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hlim).2 _ (ENNReal.ofReal_pos.mpr hε)).exists
  let J := (Finset.Iic k).filter (· ∈ I)
  have hJ : (⋃ i ∈ J, {x | t i < l i x}) = accumulate U k := by
    ext x
    simp only [J, mem_iUnion, Finset.mem_filter, Finset.mem_Iic, mem_ofPred_eq, mem_accumulate]
    exact exists_congr fun i => by by_cases hi : i ∈ I <;> simp [U, hi]
  refine ⟨J, fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
  rw [hJ]
  exact hk

private theorem peeling_of_traces (hselect : H1) (hfinite : H2) :
    ∀ (n : ℕ), 0 < n → ∀ D : Set (Space n), D.Nonempty → IsOpen D →
      Bornology.IsBounded D → Convex ℝ D → StrictConvex ℝ (closure D) → CanPeel D := by
  classical
  intro n hn D hD hopen hbound hconv hstrict K hK hKD ε hε
  obtain ⟨p, hp⟩ := hD
  obtain ⟨I, l, t, hcap, hdisj, hfull⟩ := hselect n hn D ⟨p, hp⟩ hopen hbound hconv hstrict
    (insert p K) (hK.insert p) (insert_subset hp hKD)
  obtain ⟨J, hJI, hmeasure⟩ := finite_trace_cover
    (hfinite n hn D ⟨p, hp⟩ hopen hbound hconv) hfull hε
  let e := (Fintype.equivFin J).symm
  have hmem (i : Fin (Fintype.card J)) : (e i : ℕ) ∈ I := hJI (e i).property
  let C (i : Fin (Fintype.card J)) := closure D ∩ {x | t (e i) < l (e i) x}
  have hcompact : IsCompact (closure D) := hbound.isCompact_closure
  refine ⟨Fintype.card J, C, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hne, havoid, htrace⟩ := hcap _ (hmem i)
    exact ⟨halfspace_isCup hconv _ _ hne
      (htrace.mono (inter_subset_inter_left _ frontier_subset_closure)),
      disjoint_left.mpr fun x hx hc => hx.2.not_ge (havoid x (mem_insert_of_mem _ hc))⟩
  · intro i j hij
    exact disjoint_solid_of_disjoint_traces hopen hcompact
      ((hcap _ (hmem i)).2.1 p (mem_insert p K)) ((hcap _ (hmem j)).2.1 p (mem_insert p K))
      (hdisj (hmem i) (hmem j) (fun he => hij (e.injective (Subtype.ext he))))
  · have hEq : frontier D \ (⋃ i, C i) = frontier D \ ⋃ i ∈ J, {x | t i < l i x} := by
      ext x
      simp only [mem_sdiff, mem_iUnion, mem_ofPred_eq]
      refine and_congr_right fun hx => not_congr ?_
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨e i, (e i).property, hi.2⟩
      · rintro ⟨i, hi, hlt⟩
        obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
        refine ⟨j, frontier_subset_closure hx, ?_⟩
        change t (e j) < l (e j) x
        simpa only [hj] using hlt
    rwa [hEq]

private theorem octahedron_counterexample (hoct : H3) :
    ∃ (n : ℕ) (D : Set (Space n)), 0 < n ∧ D.Nonempty ∧ IsOpen D ∧
      Bornology.IsBounded D ∧ Convex ℝ D ∧ ¬ CanPeel D := by
  let w (x : Space 3) := ∑ i, |x i|
  let D : Set (Space 3) := {x | w x < 1}
  refine ⟨3, D, by norm_num, ⟨0, by simp [D, w]⟩, isOpen_lt (by fun_prop) continuous_const,
    ?_, ?_, hoct⟩
  · apply (Metric.isBounded_closedBall (x := (0 : Space 3)) (r := 1)).subset
    intro x hx
    let B := EuclideanSpace.basisFun (Fin 3) ℝ
    have he : ∑ j, x j • B j = x := by
      simpa only [B, EuclideanSpace.basisFun_repr] using B.sum_repr x
    have hb : ‖x‖ ≤ w x := calc
      _ = ‖∑ j, x j • B j‖ := congrArg norm he.symm
      _ ≤ ∑ j, ‖x j • B j‖ := norm_sum_le _ _
      _ = _ := by simp [B, w, norm_smul]
    exact mem_closedBall_zero_iff.mpr (hb.trans (show w x < 1 from hx).le)
  · intro x hx y hy a b ha hb hab
    have hsum (u v : Space 3) : w (u + v) ≤ w u + w v := by
      simp only [w, PiLp.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => abs_add_le (u i) (v i)
    have hsmul (r : ℝ) (v : Space 3) : w (r • v) = |r| * w v := by
      simp [w, PiLp.smul_apply, abs_mul, Finset.mul_sum]
    have h := hsum (a • x) (b • y)
    rw [hsmul, hsmul, abs_of_nonneg ha, abs_of_nonneg hb] at h
    change w (a • x + b • y) < 1
    apply h.trans_lt
    have hx' : 0 < 1 - w x := sub_pos.mpr hx
    have hy' : 0 < 1 - w y := sub_pos.mpr hy
    rcases ha.eq_or_lt with hzero | hpos
    · rw [← hzero] at hab ⊢
      simpa [show b = 1 by simpa using hab] using (show w y < 1 from hy)
    · nlinarith [mul_pos hpos hx', mul_nonneg hb hy'.le]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_327324.main := by
  intro hselect hfinite hoct
  exact ⟨peeling_of_traces hselect hfinite, octahedron_counterexample hoct⟩

end OMA.R_mo_327324_R1
