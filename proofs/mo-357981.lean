import OMAStatements.S_mo_357981
open OMA.S_mo_357981
open Set MeasureTheory
open scoped ENNReal NNReal

namespace OMAGaugeProof

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma lower {n : ℕ} (μ : Measure (E n)) (φ : ℝ≥0 → ℝ≥0∞)
    (F : Set (Set (E n))) (h : ∀ C ∈ F, μ C ≤ φ (Metric.ediam C).toNNReal)
    (A : Set (E n)) : μ A ≤ hausdorffGauge φ F A := by
  apply le_trans _ (le_iSup_of_le (1 : ℝ) (le_iSup_of_le (by norm_num : (0 : ℝ) < 1) le_rfl))
  unfold hausdorffApprox
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun hF =>
    le_iInf fun _ => le_iInf fun hA => ?_
  exact (measure_mono hA).trans ((measure_biUnion_le μ hs id).trans
    (ENNReal.tsum_le_tsum fun C : s => h C (hF C.property)))

lemma upper {n : ℕ} {ι : Type} [Countable ι] (φ : ℝ≥0 → ℝ≥0∞)
    (F : Set (Set (E n))) (A : Set (E n)) (δ : ℝ) (C : ι → Set (E n))
    (hF : ∀ i, C i ∈ F) (hd : ∀ i, Metric.ediam (C i) < ENNReal.ofReal δ)
    (hA : A ⊆ ⋃ i, C i) :
    hausdorffApprox φ F δ A ≤ ∑' i, φ (Metric.ediam (C i)).toNNReal := by
  classical
  let s := Set.range C
  have hs : s.Countable := Set.countable_range C
  have hsF : s ⊆ F := by rintro _ ⟨i, rfl⟩; exact hF i
  have hsd : ∀ D ∈ s, Metric.ediam D < ENNReal.ofReal δ := by
    rintro _ ⟨i, rfl⟩
    exact hd i
  have hsA : A ⊆ ⋃ D ∈ s, D := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hA hx)
    exact Set.mem_iUnion₂.mpr ⟨C i, ⟨i, rfl⟩, hi⟩
  let j : s → ι := fun D => Classical.choose D.property
  have hj (D : s) : C (j D) = D.val := Classical.choose_spec D.property
  have hinj : Function.Injective j := by
    intro D B h
    apply Subtype.ext
    rw [← hj D, ← hj B, h]
  have hh : hausdorffApprox φ F δ A ≤ ∑' D : s, φ (Metric.ediam D.val).toNNReal := by
    unfold hausdorffApprox
    exact iInf_le_of_le s (iInf_le_of_le hs (iInf_le_of_le hsF
      (iInf_le_of_le hsd (iInf_le_of_le hsA le_rfl))))
  apply hh.trans
  simpa only [hj] using
    (ENNReal.tsum_comp_le_tsum_of_injective hinj fun i => φ (Metric.ediam (C i)).toNNReal)

noncomputable def scale (k : ℕ) : ℝ := (1 / 3 : ℝ) ^ k

lemma scale_pos (k : ℕ) : 0 < scale k := pow_pos (by norm_num) _

noncomputable def code (k : ℕ) (t : ℝ≥0) : ℝ :=
  scale k * (1 + (t : ℝ) / (1 + (t : ℝ)))

lemma code_bounds (k : ℕ) (t : ℝ≥0) :
    scale k ≤ code k t ∧ code k t < 2 * scale k := by
  have ht : 0 ≤ (t : ℝ) := t.2
  have hd : 0 < 1 + (t : ℝ) := by linarith
  have h₀ := div_nonneg ht hd.le
  have h₁ : (t : ℝ) / (1 + (t : ℝ)) < 1 := (div_lt_iff₀ hd).2 (by linarith)
  unfold code
  constructor
  · simpa using mul_le_mul_of_nonneg_left (show 1 ≤ 1 + (t : ℝ) / (1 + (t : ℝ)) by linarith)
      (scale_pos k).le
  · rw [mul_comm 2]
    exact mul_lt_mul_of_pos_left (by linarith) (scale_pos k)

lemma scale_sep {k l : ℕ} (h : k < l) : 2 * scale l < scale k := by
  have hp : scale l ≤ scale (k + 1) := by
    unfold scale
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have he : scale (k + 1) = scale k / 3 := by
    unfold scale
    rw [pow_succ]
    ring
  linarith [scale_pos k]

lemma code_inj {k l : ℕ} {s t : ℝ≥0} (h : code k s = code l t) : s = t := by
  have hb := code_bounds k s
  have hc := code_bounds l t
  have hkl : k = l := by
    rcases lt_trichotomy k l with hk | hk | hk
    · linarith [scale_sep hk]
    · exact hk
    · linarith [scale_sep hk]
  subst l
  have hf : 1 + (s : ℝ) / (1 + (s : ℝ)) = 1 + (t : ℝ) / (1 + (t : ℝ)) :=
    (mul_left_cancel₀ (scale_pos k).ne' h)
  have hs : 0 < 1 + (s : ℝ) := by linarith [s.2]
  have ht : 0 < 1 + (t : ℝ) := by linarith [t.2]
  have hst : (s : ℝ) / (1 + (s : ℝ)) = (t : ℝ) / (1 + (t : ℝ)) := by linarith
  have he := (div_eq_div_iff hs.ne' ht.ne').mp hst
  exact NNReal.eq (by nlinarith)

noncomputable def tariff (d : ℝ≥0) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (t : ℝ≥0) (_ : code k t = (d : ℝ)), (t : ℝ≥0∞)

lemma tariff_code (k : ℕ) (t : ℝ≥0) :
    tariff (Real.toNNReal (code k t)) = t := by
  have hd : 0 ≤ code k t := (scale_pos k).le.trans (code_bounds k t).1
  unfold tariff
  rw [Real.coe_toNNReal _ hd]
  refine le_antisymm (iSup_le fun l => iSup_le fun s => iSup_le fun h => ?_) ?_
  · rw [code_inj h]
  · exact le_iSup_of_le k (le_iSup_of_le t (le_iSup_of_le rfl le_rfl))

lemma padded {n : ℕ} (μ : Measure (E n)) (hzero : ∀ x : E n, μ {x} = 0)
    (v : E n) (hv : ‖v‖ = 1) (x : E n) (B : Set (E n)) (hB : MeasurableSet B)
    {d : ℝ} (hd : 0 ≤ d) (hsub : B ⊆ Metric.closedBall x (d / 2)) :
    ∃ C : Set (E n), MeasurableSet C ∧ B ⊆ C ∧
      μ C = μ B ∧ Metric.ediam C = ENNReal.ofReal d := by
  let y : E n := (d / 2) • v
  have hr : 0 ≤ d / 2 := by positivity
  have hy : ‖y‖ = d / 2 := by
    rw [show y = (d / 2) • v from rfl, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
  let P : Set (E n) := {x + y} ∪ {x - y}
  have hmP : MeasurableSet P := (measurableSet_singleton _).union (measurableSet_singleton _)
  have hz : μ P = 0 := by
    apply le_antisymm _ zero_le
    calc
      μ P ≤ μ {x + y} + μ {x - y} := measure_union_le _ _
      _ = 0 := by rw [hzero, hzero, add_zero]
  let C := B ∪ P
  have hBC : B ⊆ C := Set.subset_union_left
  refine ⟨C, hB.union hmP, hBC, le_antisymm ?_ (measure_mono hBC), ?_⟩
  · calc
      μ C ≤ μ B + μ P := measure_union_le _ _
      _ = μ B := by rw [hz, add_zero]
  · have hP : P ⊆ Metric.closedBall x (d / 2) := by
      intro z hz
      rcases hz with hz | hz
      · have : z = x + y := hz
        subst z
        rw [Metric.mem_closedBall, dist_eq_norm, show x + y - x = y by abel, hy]
      · have : z = x - y := hz
        subst z
        rw [Metric.mem_closedBall, dist_eq_norm, show x - y - x = -y by abel, norm_neg, hy]
    have hC : C ⊆ Metric.closedBall x (d / 2) := Set.union_subset hsub hP
    apply le_antisymm
    · apply Metric.ediam_le
      intro a ha b hb
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      have ha' := Metric.mem_closedBall.mp (hC ha)
      have hb' := Metric.mem_closedBall.mp (hC hb)
      linarith [dist_triangle_right a b x]
    · have hdist : dist (x + y) (x - y) = d := by
        rw [dist_eq_norm, show x + y - (x - y) = (2 : ℝ) • y by module,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hy]
        ring
      rw [← hdist, ← edist_dist]
      exact Metric.edist_le_ediam_of_mem (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))

lemma tariff_upper {n : ℕ} [Nontrivial (E n)] (μ : Measure (E n))
    (hzero : ∀ x : E n, μ {x} = 0) (A : Set (E n)) (hA : MeasurableSet A) :
    hausdorffGauge tariff {C | MeasurableSet C ∧ μ C ≤ tariff (Metric.ediam C).toNNReal} A ≤ μ A := by
  classical
  by_cases hfin : μ A = ⊤
  · rw [hfin]; exact le_top
  unfold hausdorffGauge
  refine iSup_le fun δ => iSup_le fun hδ => ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 2 by positivity)
    (show (1 / 3 : ℝ) < 1 by norm_num)
  change scale k < δ / 2 at hk
  obtain ⟨v, hv⟩ := exists_norm_eq (E n) (show (0 : ℝ) ≤ 1 by norm_num)
  obtain ⟨x, hx⟩ := TopologicalSpace.exists_dense_seq (E n)
  let B : ℕ → Set (E n) := fun i => A ∩ Metric.ball (x i) (scale k / 2)
  let D : ℕ → Set (E n) := disjointed B
  have hm : ∀ i, MeasurableSet (D i) :=
    MeasurableSet.disjointed (fun _ => hA.inter Metric.isOpen_ball.measurableSet)
  have hD (i : ℕ) : D i ⊆ B i := disjointed_le B i
  have hcover : (⋃ i, D i) = A := by
    change (⋃ i, disjointed B i) = A
    rw [iUnion_disjointed]
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      exact hi.1
    · intro hp
      obtain ⟨i, hi⟩ := (Metric.denseRange_iff.mp hx) p (scale k / 2)
        (by linarith [scale_pos k])
      exact Set.mem_iUnion.mpr ⟨i, hp, Metric.mem_ball.mpr hi⟩
  have hsum : (∑' i, μ (D i)) = μ A := by
    rw [← measure_iUnion (disjoint_disjointed B) hm, hcover]
  let t : ℕ → ℝ≥0 := fun i => (μ (D i)).toNNReal
  have ht (i : ℕ) : (t i : ℝ≥0∞) = μ (D i) :=
    ENNReal.coe_toNNReal (ne_of_lt ((measure_mono (hD i)).trans_lt
      ((measure_mono (Set.inter_subset_left : B i ⊆ A)).trans_lt (lt_top_iff_ne_top.mpr hfin))))
  have hpad (i : ℕ) : ∃ C : Set (E n), MeasurableSet C ∧ D i ⊆ C ∧
      μ C = μ (D i) ∧ Metric.ediam C = ENNReal.ofReal (code k (t i)) := by
    have hc := code_bounds k (t i)
    apply padded μ hzero v hv (x i) (D i) (hm i) ((scale_pos k).le.trans hc.1)
    intro z hz
    have hball := Metric.mem_ball.mp (hD i hz).2
    exact Metric.mem_closedBall.mpr (by linarith)
  choose C hC hDC hμC hdC using hpad
  have hcost (i : ℕ) : tariff (Metric.ediam (C i)).toNNReal = μ (D i) := by
    have hp : 0 ≤ code k (t i) := (scale_pos k).le.trans (code_bounds k (t i)).1
    rw [hdC]
    change tariff (Real.toNNReal (code k (t i))) = μ (D i)
    rw [tariff_code, ht]
  calc
    _ ≤ ∑' i, tariff (Metric.ediam (C i)).toNNReal := by
      apply upper tariff _ A δ C
      · intro i
        exact ⟨hC i, by rw [hμC, hcost]⟩
      · intro i
        rw [hdC, ENNReal.ofReal_lt_ofReal_iff hδ]
        linarith [(code_bounds k (t i)).2]
      · rw [← hcover]
        exact Set.iUnion_mono hDC
    _ = μ A := by simpa only [hcost] using hsum

lemma singleton_sum {n : ℕ} {ι : Type} [Countable ι] (μ : Measure (E n))
    (a : ℝ≥0∞) (ha : ∀ x : E n, μ {x} = a) (f : ι → E n)
    (hf : Function.Injective f) : μ (⋃ i, ({f i} : Set (E n))) = ∑' _ : ι, a := by
  have hd : Pairwise (Function.onFun Disjoint fun i => ({f i} : Set (E n))) := by
    intro i j hij
    exact Set.disjoint_singleton.mpr (hf.ne hij)
  rw [measure_iUnion hd (fun _ => measurableSet_singleton _)]
  simp only [ha]

lemma countable_of_finite_mass {n : ℕ} (μ : Measure (E n)) (a : ℝ≥0∞) (ha : a ≠ 0)
    (hp : ∀ x : E n, μ {x} = a) (A : Set (E n)) (hA : μ A ≠ ⊤) : A.Countable := by
  classical
  by_contra hn
  have hi : A.Infinite := fun h => hn h.countable
  letI := hi.to_subtype
  let e := Infinite.natEmbedding A
  let f : ℕ → E n := fun i => (e i).val
  have hsub : (⋃ i, ({f i} : Set (E n))) ⊆ A := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hxi : x = f i := hi
    rw [hxi]
    exact (e i).property
  have h := measure_mono (μ := μ) hsub
  rw [singleton_sum μ a hp f (Subtype.val_injective.comp e.injective),
    ENNReal.tsum_const_eq_top_of_ne_zero ha] at h
  exact hA (top_le_iff.mp h)

lemma singleton_gauge {n : ℕ} (μ : Measure (E n)) (a : ℝ≥0∞)
    (ha : ∀ x : E n, μ {x} = a)
    (hc : ∀ A : Set (E n), μ A ≠ ⊤ → A.Countable) :
    ∃ (φ : ℝ≥0 → ℝ≥0∞) (F : Set (Set (E n))),
      (∀ C ∈ F, MeasurableSet C) ∧
      (∀ (Λ : E n ≃ᵢ E n) (C : Set (E n)), C ∈ F → Λ '' C ∈ F) ∧
      ∀ A : Set (E n), MeasurableSet A → μ A = hausdorffGauge φ F A := by
  classical
  let F : Set (Set (E n)) := Set.range fun x : E n => {x}
  refine ⟨fun _ => a, F, ?_, ?_, ?_⟩
  · rintro C ⟨x, rfl⟩
    exact measurableSet_singleton x
  · rintro Λ C ⟨x, rfl⟩
    exact ⟨Λ x, by simp⟩
  · intro A _
    apply le_antisymm (lower μ (fun _ => a) F ?_ A)
    · by_cases hA : μ A = ⊤
      · rw [hA]; exact le_top
      letI := (hc A hA).to_subtype
      unfold hausdorffGauge
      refine iSup_le fun δ => iSup_le fun hδ => ?_
      let C : A → Set (E n) := fun x => {x.val}
      have heq : (⋃ i, C i) = A := by
        ext x
        constructor
        · intro hx
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
          have he : x = i.val := hi
          exact he ▸ i.property
        · intro hx
          exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, rfl⟩
      calc
        _ ≤ ∑' _ : A, a := by
          apply upper (fun _ => a) F A δ C
          · intro i
            exact ⟨i.val, rfl⟩
          · intro i
            change Metric.ediam ({i.val} : Set (E n)) < ENNReal.ofReal δ
            simpa using ENNReal.ofReal_pos.mpr hδ
          · exact heq.ge
        _ = μ A := by
          rw [← singleton_sum μ a ha Subtype.val Subtype.val_injective]
          exact congrArg (fun S : Set (E n) => μ S) heq
    · rintro C ⟨x, rfl⟩
      exact (ha x).le

end OMAGaugeProof

open OMAGaugeProof

theorem OMA.solution : type_of% @OMA.S_mo_357981.main := by
  intro n μ hμ
  have hp (x : E n) : μ {x} = μ {0} := by
    simpa using hμ (IsometryEquiv.addRight x) ({0} : Set (E n)) (measurableSet_singleton _)
  by_cases ha : μ ({0} : Set (E n)) = 0
  · by_cases hn : Nontrivial (E n)
    · letI := hn
      let F : Set (Set (E n)) := {C | MeasurableSet C ∧ μ C ≤ tariff (Metric.ediam C).toNNReal}
      refine ⟨tariff, F, fun C hC => hC.1, ?_, ?_⟩
      · intro Λ C hC
        change MeasurableSet (Λ '' C) ∧ μ (Λ '' C) ≤ tariff (Metric.ediam (Λ '' C)).toNNReal
        refine ⟨(Λ.toHomeomorph.toMeasurableEquiv.measurableSet_image).mpr hC.1, ?_⟩
        rw [hμ Λ C hC.1, Λ.isometry.ediam_image]
        exact hC.2
      · intro A hA
        exact le_antisymm (lower μ tariff F (fun C hC => hC.2) A)
          (tariff_upper μ (fun x => (hp x).trans ha) A hA)
    · letI : Subsingleton (E n) := not_nontrivial_iff_subsingleton.mp hn
      exact singleton_gauge μ _ hp (fun A _ => Set.Countable.of_subsingleton A)
  · exact singleton_gauge μ _ hp (countable_of_finite_mass μ _ ha hp)
