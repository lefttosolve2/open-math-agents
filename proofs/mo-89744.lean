import OMAStatements.S_mo_89744

open Set TopologicalSpace
open scoped MeasureTheory
open OMA.S_mo_89744

namespace OMA.S_mo_89744.Proof

private lemma eq_on_evaluations {X : Type*} [MetricSpace X] {S : Set X} {E : Set C(X, ℝ)}
    (hE : MeasurableSet[evaluations S] E) {f g : C(X, ℝ)} (hfg : ∀ y ∈ S, f y = g y) :
    f ∈ E ↔ g ∈ E := by
  let invMS : MeasurableSpace C(X, ℝ) :=
    { MeasurableSet' := fun E => ∀ f g : C(X, ℝ), (∀ y ∈ S, f y = g y) → (f ∈ E ↔ g ∈ E)
      measurableSet_empty := fun _ _ _ => Iff.rfl
      measurableSet_compl := fun _ h f g hfg => (h f g hfg).not
      measurableSet_iUnion := fun _ hF f g hfg => by
        simp only [mem_iUnion]
        exact exists_congr fun n => hF n f g hfg }
  have hle : evaluations S ≤ invMS := iSup_le fun y => by
    rintro E ⟨t, -, rfl⟩ f g hfg
    simp only [mem_preimage, hfg y.val y.prop]
  exact hle E hE f g hfg

private lemma evaluations_mono {X : Type*} [MetricSpace X] {S T : Set X} (h : S ⊆ T) :
    evaluations S ≤ evaluations T :=
  iSup_le fun ⟨x, hx⟩ =>
    le_iSup (fun y : T => MeasurableSpace.comap (fun f : C(X, ℝ) => f y) (borel ℝ)) ⟨x, h hx⟩

private lemma germ_mono {X : Type*} [MetricSpace X] {D₁ D₂ : Closeds X} (h : D₁ ≤ D₂) :
    germ D₁ ≤ germ D₂ :=
  le_iInf fun r => (iInf_le _ r).trans (evaluations_mono (Metric.thickening_subset_of_subset r.val h))

private lemma measurable_eval_germ_iff {X : Type*} [MetricSpace X] (D : Closeds X) (x : X) :
    @Measurable _ _ (germ D) (borel ℝ) (fun f : C(X, ℝ) => f x) ↔ x ∈ D := by
  constructor
  · intro hm
    by_contra hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp D.isClosed.isOpen_compl x hx
    let r : ℝ := δ / 2
    have hr : 0 < r := half_pos hδ
    let g : C(X, ℝ) :=
      ⟨fun y => max 0 (1 - dist x y / r),
        continuous_const.max (continuous_const.sub ((continuous_const.dist continuous_id).div_const r))⟩
    have hg_zero : ∀ y ∈ Metric.thickening r D.carrier, g y = (0 : C(X, ℝ)) y := by
      intro y hy
      obtain ⟨z, hzD, hyz⟩ := Metric.mem_thickening_iff.mp hy
      have hxz : δ ≤ dist x z := by
        by_contra hlt
        push Not at hlt
        exact hball (by rw [Metric.mem_ball, dist_comm]; exact hlt) hzD
      have hxy : r ≤ dist x y := by
        have := dist_triangle x y z
        dsimp [r] at hyz ⊢
        linarith
      have hdiv : 1 ≤ dist x y / r := (one_le_div hr).mpr hxy
      exact max_eq_left (by linarith)
    have hE_germ : MeasurableSet[germ D] ((fun f : C(X, ℝ) => f x) ⁻¹' Ioi (1 / 2 : ℝ)) :=
      hm (MeasurableSpace.measurableSet_generateFrom (show IsOpen (Ioi (1 / 2 : ℝ)) from isOpen_Ioi))
    have hE_eval := MeasurableSpace.measurableSet_iInf.mp hE_germ ⟨r, hr⟩
    have hg_mem : g ∈ (fun f : C(X, ℝ) => f x) ⁻¹' Ioi (1 / 2 : ℝ) := by
      change (1 / 2 : ℝ) < max 0 (1 - dist x x / r)
      simp; norm_num
    have h0_mem : (0 : C(X, ℝ)) ∈ (fun f : C(X, ℝ) => f x) ⁻¹' Ioi (1 / 2 : ℝ) :=
      (eq_on_evaluations hE_eval hg_zero).mp hg_mem
    change (1 / 2 : ℝ) < 0 at h0_mem
    linarith
  · intro hx s hs
    refine MeasurableSpace.measurableSet_iInf.mpr fun r => ?_
    exact le_iSup
      (fun y : Metric.thickening r.val D.carrier =>
        MeasurableSpace.comap (fun f : C(X, ℝ) => f y) (borel ℝ))
      ⟨x, Metric.self_subset_thickening r.prop D.carrier hx⟩ _ ⟨s, hs, rfl⟩

private lemma germ_le_iff {X : Type*} [MetricSpace X] (D₁ D₂ : Closeds X) :
    germ D₁ ≤ germ D₂ ↔ D₁ ≤ D₂ :=
  ⟨fun h x hx => (measurable_eval_germ_iff D₂ x).mp
    (fun _ hs => h _ ((measurable_eval_germ_iff D₁ x).mpr hx hs)), germ_mono⟩

private lemma germ_right_continuous {X : Type*} [MetricSpace X] (D : Closeds X) :
    germ D = ⨅ r : Ioi (0 : ℝ),
      germ ⟨Metric.cthickening r D.carrier, Metric.isClosed_cthickening⟩ := by
  refine le_antisymm (le_iInf fun _ => germ_mono (Metric.self_subset_cthickening D.carrier)) ?_
  refine le_iInf fun ε => ?_
  have hε : 0 < ε.val := ε.prop
  let r_nn : NNReal := ⟨ε.val / 3, by linarith⟩
  let r : Ioi (0 : ℝ) := ⟨ε.val / 3, show (0 : ℝ) < ε.val / 3 by linarith⟩
  refine (iInf_le _ r).trans ((iInf_le _ r).trans (evaluations_mono ?_))
  have h1 := Metric.cthickening_subset_thickening (δ₁ := r_nn) (δ₂ := 2 * ε.val / 3)
    (show (r_nn : ℝ) < 2 * ε.val / 3 by change ε.val / 3 < 2 * ε.val / 3; linarith) D.carrier
  have h2 := Metric.thickening_subset_of_subset r.val h1
  have h3 := Metric.thickening_thickening_subset r.val (2 * ε.val / 3) D.carrier
  rw [show r.val + 2 * ε.val / 3 = ε.val by dsimp [r]; ring] at h3
  exact h2.trans h3

private lemma continuous_borel_measurable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} (hf : Continuous f) : @Measurable α β (borel α) (borel β) f := by
  let _ : MeasurableSpace α := borel α
  intro s hs
  induction hs with
  | basic t ht => exact MeasurableSpace.measurableSet_generateFrom (ht.preimage hf)
  | empty => exact MeasurableSet.empty
  | compl t _ ih => exact ih.compl
  | iUnion g _ ih => rw [preimage_iUnion]; exact MeasurableSet.iUnion ih

private lemma continuous_eval_pt {X : Type*} [MetricSpace X] [CompactSpace X] (x : X) :
    Continuous (fun f : C(X, ℝ) => f x) :=
  Metric.continuous_iff.mpr fun _ ε hε =>
    ⟨ε, hε, fun _ hfg => (ContinuousMap.dist_apply_le_dist x).trans_lt hfg⟩

private lemma borel_eq_germ_top {X : Type*} [MetricSpace X] [CompactSpace X] :
    germ (⊤ : Closeds X) = borel C(X, ℝ) := by
  by_cases hX : IsEmpty X
  · have : Subsingleton C(X, ℝ) := ⟨fun _ _ => ContinuousMap.ext fun x => isEmptyElim x⟩
    ext E
    rcases eq_empty_or_nonempty E with rfl | ⟨f, hf⟩
    · simp
    · have hE : E = univ := eq_univ_iff_forall.mpr fun g => by rwa [Subsingleton.elim g f]
      rw [hE]; simp
  · rw [not_isEmpty_iff] at hX
    have hthick : ∀ r : Ioi (0 : ℝ), Metric.thickening r.val (univ : Set X) = univ := fun r =>
      eq_univ_of_subset (Metric.self_subset_thickening r.prop (univ : Set X)) rfl
    have hgerm_top : germ (⊤ : Closeds X) = evaluations (univ : Set X) := by
      change ⨅ r : Ioi (0 : ℝ), evaluations (Metric.thickening r.val (univ : Set X)) = _
      simp_rw [hthick]
      exact iInf_const
    rw [hgerm_top]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun x => ?_
      rintro E ⟨t, ht, rfl⟩
      exact continuous_borel_measurable (continuous_eval_pt x.val) ht
    · obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense X
      have : Countable D₀ := hD₀_count.to_subtype
      have hIcc_meas : ∀ (a b : ℝ), MeasurableSet[borel ℝ] (Icc a b) := fun a b => by
        rw [← compl_compl (Icc a b)]
        exact (MeasurableSpace.measurableSet_generateFrom
          (show IsOpen (Icc a b)ᶜ from isClosed_Icc.isOpen_compl)).compl
      have hcb_meas : ∀ (f₀ : C(X, ℝ)) (ε : ℝ), 0 ≤ ε →
          MeasurableSet[evaluations (univ : Set X)] (Metric.closedBall f₀ ε) := by
        intro f₀ ε hε
        have heq : Metric.closedBall f₀ ε =
            ⋂ x : D₀, (fun f : C(X, ℝ) => f x.val) ⁻¹' Icc (f₀ x.val - ε) (f₀ x.val + ε) := by
          ext f
          simp only [Metric.mem_closedBall, mem_iInter, mem_preimage, mem_Icc]
          refine ⟨fun h x => ?_, fun h => (ContinuousMap.dist_le hε).mpr fun x => ?_⟩
          · have hle := (ContinuousMap.dist_apply_le_dist x.val).trans h
            rw [Real.dist_eq, abs_le] at hle
            constructor <;> linarith
          · have hclosed : IsClosed {y : X | dist (f y) (f₀ y) ≤ ε} :=
              isClosed_le (f.continuous.dist f₀.continuous) continuous_const
            have hsub : D₀ ⊆ {y : X | dist (f y) (f₀ y) ≤ ε} := fun y hy => by
              have hxy := h ⟨y, hy⟩
              show dist (f y) (f₀ y) ≤ ε
              rw [Real.dist_eq, abs_le]
              constructor <;> linarith
            have huniv : {y : X | dist (f y) (f₀ y) ≤ ε} = univ := by
              rw [← hclosed.closure_eq]
              exact eq_univ_of_subset (closure_mono hsub) hD₀_dense.closure_eq
            exact (eq_univ_iff_forall.mp huniv) x
        rw [heq]
        exact MeasurableSet.iInter fun x => le_iSup
          (fun y : (univ : Set X) => MeasurableSpace.comap (fun f : C(X, ℝ) => f y) (borel ℝ))
          ⟨x.val, mem_univ _⟩ _ ⟨_, hIcc_meas _ _, rfl⟩
      have hob_meas : ∀ (f₀ : C(X, ℝ)) (ε : ℝ), 0 < ε →
          MeasurableSet[evaluations (univ : Set X)] (Metric.ball f₀ ε) := by
        intro f₀ ε hε
        have heq : Metric.ball f₀ ε = ⋃ n : ℕ, Metric.closedBall f₀ (ε * (n : ℝ) / ((n : ℝ) + 1)) := by
          ext f
          simp only [Metric.mem_ball, mem_iUnion, Metric.mem_closedBall]
          constructor
          · intro hlt
            obtain ⟨n, hn⟩ := exists_nat_gt (ε / (ε - dist f f₀))
            refine ⟨n, ?_⟩
            have hpos : 0 < ε - dist f f₀ := sub_pos.mpr hlt
            have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            rw [le_div_iff₀ hn1]
            have h1 : ε < (n : ℝ) * (ε - dist f f₀) := (div_lt_iff₀ hpos).mp hn
            nlinarith
          · rintro ⟨n, hle⟩
            have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            exact hle.trans_lt (by rw [div_lt_iff₀ hn1]; nlinarith)
        rw [heq]
        exact MeasurableSet.iUnion fun n => hcb_meas f₀ _ (by positivity)
      obtain ⟨S, hS_count, hS_dense⟩ := TopologicalSpace.exists_countable_dense C(X, ℝ)
      have : Countable S := hS_count.to_subtype
      refine MeasurableSpace.generateFrom_le fun U hU => ?_
      let I (f : S) := {q : ℚ // 0 < (q : ℝ) ∧ Metric.ball f.val (q : ℝ) ⊆ U}
      have hU_eq : U = ⋃ f : S, ⋃ q : I f, Metric.ball f.val (q.val : ℝ) := by
        ext g
        simp only [mem_iUnion]
        refine ⟨fun hg => ?_, fun ⟨_, q, hg⟩ => q.prop.2 hg⟩
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (show IsOpen U from hU) g hg
        obtain ⟨q, hq0, hqr⟩ := exists_rat_btwn (half_pos hr)
        obtain ⟨f, hfg, hfS⟩ := hS_dense.inter_open_nonempty (Metric.ball g (q : ℝ))
          Metric.isOpen_ball ⟨g, Metric.mem_ball_self hq0⟩
        have hsub : Metric.ball f (q : ℝ) ⊆ U := fun h hh => hball <| by
          rw [Metric.mem_ball] at hh hfg ⊢
          linarith [dist_triangle h f g]
        exact ⟨⟨f, hfS⟩, ⟨q, hq0, hsub⟩, by rw [Metric.mem_ball, dist_comm]; exact Metric.mem_ball.mp hfg⟩
      rw [hU_eq]
      exact MeasurableSet.iUnion fun f =>
        MeasurableSet.iUnion fun q => hob_meas f.val (q.val : ℝ) q.prop.1

private lemma measurableSet_generateFrom_singleton {α : Type*} {S E : Set α}
    (hE : MeasurableSet[MeasurableSpace.generateFrom {S}] E) :
    E = ∅ ∨ E = S ∨ E = Sᶜ ∨ E = univ := by
  let m : MeasurableSpace α :=
    { MeasurableSet' := fun E => E = ∅ ∨ E = S ∨ E = Sᶜ ∨ E = univ
      measurableSet_empty := Or.inl rfl
      measurableSet_compl := fun _ h => by
        rcases h with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr compl_empty))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl (compl_compl S))
        · exact Or.inl compl_univ
      measurableSet_iUnion := fun F hF => by
        by_cases hU : ∃ n, F n = univ
        · obtain ⟨n, hn⟩ := hU
          exact Or.inr (Or.inr (Or.inr (eq_univ_of_subset (subset_iUnion F n) hn)))
        · by_cases hS : ∃ n, F n = S
          · by_cases hSc : ∃ m, F m = Sᶜ
            · obtain ⟨n, hn⟩ := hS; obtain ⟨m, hm⟩ := hSc
              refine Or.inr (Or.inr (Or.inr (eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr ?_)))
              by_cases hx : x ∈ S
              · exact ⟨n, hn.symm ▸ hx⟩
              · exact ⟨m, hm.symm ▸ hx⟩
            · obtain ⟨n, hn⟩ := hS
              refine Or.inr (Or.inl (Subset.antisymm (iUnion_subset fun k => ?_) (hn ▸ subset_iUnion F n)))
              rcases hF k with hk | hk | hk | hk
              · simp [hk]
              · simp [hk]
              · exact (hSc ⟨k, hk⟩).elim
              · exact (hU ⟨k, hk⟩).elim
          · by_cases hSc : ∃ m, F m = Sᶜ
            · obtain ⟨m, hm⟩ := hSc
              refine Or.inr (Or.inr (Or.inl (Subset.antisymm (iUnion_subset fun k => ?_) (hm ▸ subset_iUnion F m))))
              rcases hF k with hk | hk | hk | hk
              · simp [hk]
              · exact (hS ⟨k, hk⟩).elim
              · simp [hk]
              · exact (hU ⟨k, hk⟩).elim
            · refine Or.inl (eq_empty_iff_forall_notMem.mpr fun x hx => ?_)
              obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
              rcases hF k with hk | hk | hk | hk
              · rw [hk] at hxk; exact hxk
              · exact hS ⟨k, hk⟩
              · exact hSc ⟨k, hk⟩
              · exact hU ⟨k, hk⟩ }
  exact (MeasurableSpace.generateFrom_le (m := m) fun E h => by
    rw [mem_singleton_iff.mp h]; exact Or.inr (Or.inl rfl)) E hE

private lemma inf_generateFrom_singleton_eq_bot {α : Type*} {S T : Set α}
    {x₀ x₁ x₂ : α} (h0S : x₀ ∈ S) (h0T : x₀ ∈ T) (h1S : x₁ ∈ S) (h1T : x₁ ∉ T) (h2S : x₂ ∉ S) :
    MeasurableSpace.generateFrom {S} ⊓ MeasurableSpace.generateFrom {T} = ⊥ := by
  refine le_bot_iff.mp fun E ⟨hES, hET⟩ => ?_
  rw [MeasurableSpace.measurableSet_bot_iff]
  have h1 := measurableSet_generateFrom_singleton hES
  have h2 := measurableSet_generateFrom_singleton hET
  rcases h1 with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · rcases h2 with h | h | h | h
    · exact False.elim (by rw [h] at h0S; exact h0S)
    · exact False.elim (h1T (h ▸ h1S))
    · exact False.elim ((h ▸ h0S) h0T)
    · exact False.elim (h2S (h.symm ▸ mem_univ x₂))
  · rcases h2 with h | h | h | h
    · exact False.elim (by have : x₂ ∈ Sᶜ := h2S; rw [h] at this; exact this)
    · exact False.elim ((h.symm ▸ h0T) h0S)
    · exact False.elim (by have : x₁ ∈ Tᶜ := h1T; rw [← h] at this; exact this h1S)
    · exact False.elim ((h.symm ▸ mem_univ x₀) h0S)
  · exact Or.inr rfl

private lemma nondistributive_borel {X : Type*} [MetricSpace X] [CompactSpace X] (hX : Nonempty X) :
    ∃ a b c : MeasurableSpace C(X, ℝ),
      a ≤ borel C(X, ℝ) ∧ b ≤ borel C(X, ℝ) ∧ c ≤ borel C(X, ℝ) ∧
      a ⊓ (b ⊔ c) ≠ (a ⊓ b) ⊔ (a ⊓ c) := by
  obtain ⟨x₀⟩ := hX
  let ev : C(X, ℝ) → ℝ := fun f => f x₀
  have hev := continuous_borel_measurable (continuous_eval_pt x₀)
  let S₁ : Set C(X, ℝ) := ev ⁻¹' Iio 1
  let S₂ : Set C(X, ℝ) := ev ⁻¹' (Iio 0 ∪ Ico 1 2)
  let S₃ : Set C(X, ℝ) := ev ⁻¹' (Iio 0 ∪ Ici 2)
  have hIio : ∀ r : ℝ, MeasurableSet[borel ℝ] (Iio r) := fun r =>
    MeasurableSpace.measurableSet_generateFrom (show IsOpen (Iio r) from isOpen_Iio)
  have hIci : ∀ r : ℝ, MeasurableSet[borel ℝ] (Ici r) := fun r => by
    rw [← compl_Iio]; exact (hIio r).compl
  have hIco : ∀ r s : ℝ, MeasurableSet[borel ℝ] (Ico r s) := fun r s => by
    rw [← Ici_inter_Iio]; exact (hIci r).inter (hIio s)
  let a := MeasurableSpace.generateFrom {S₁}
  let b := MeasurableSpace.generateFrom {S₂}
  let c := MeasurableSpace.generateFrom {S₃}
  refine ⟨a, b, c,
    MeasurableSpace.generateFrom_le fun _ h => by rw [mem_singleton_iff.mp h]; exact hev (hIio 1),
    MeasurableSpace.generateFrom_le fun _ h => by
      rw [mem_singleton_iff.mp h]; exact hev ((hIio 0).union (hIco 1 2)),
    MeasurableSpace.generateFrom_le fun _ h => by
      rw [mem_singleton_iff.mp h]; exact hev ((hIio 0).union (hIci 2)), ?_⟩
  have hS₁_eq : S₁ = (S₂ ∩ S₃) ∪ (S₂ᶜ ∩ S₃ᶜ) := by
    ext f
    simp only [S₁, S₂, S₃, mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_compl_iff,
      mem_Ico, mem_Ici]
    constructor
    · intro h
      by_cases h0 : ev f < 0
      · exact Or.inl ⟨Or.inl h0, Or.inl h0⟩
      · exact Or.inr ⟨by rintro (h' | ⟨h1, _⟩) <;> linarith, by rintro (h' | h2) <;> linarith⟩
    · rintro (⟨h2, h3⟩ | ⟨h2, h3⟩)
      · rcases h2 with h2 | ⟨_, _⟩
        · linarith
        · rcases h3 with h3 | h3 <;> linarith
      · push Not at h2 h3
        by_contra h1
        push Not at h1
        linarith [h2.2 h1, h3.2]
  have hS₁_lhs : MeasurableSet[a ⊓ (b ⊔ c)] S₁ := by
    refine ⟨MeasurableSpace.measurableSet_generateFrom rfl, ?_⟩
    rw [hS₁_eq]
    have h2 : MeasurableSet[b ⊔ c] S₂ :=
      (le_sup_left : b ≤ b ⊔ c) _ (MeasurableSpace.measurableSet_generateFrom rfl)
    have h3 : MeasurableSet[b ⊔ c] S₃ :=
      (le_sup_right : c ≤ b ⊔ c) _ (MeasurableSpace.measurableSet_generateFrom rfl)
    exact (h2.inter h3).union (h2.compl.inter h3.compl)
  let f₀ : C(X, ℝ) := ContinuousMap.const X (-1 : ℝ)
  let f₁ : C(X, ℝ) := ContinuousMap.const X (0 : ℝ)
  let f₂ : C(X, ℝ) := ContinuousMap.const X (1 : ℝ)
  have hab : a ⊓ b = ⊥ :=
    inf_generateFrom_singleton_eq_bot (x₀ := f₀) (x₁ := f₁) (x₂ := f₂)
      (by simp [S₁, ev, f₀]) (by simp [S₂, ev, f₀]) (by simp [S₁, ev, f₁]) (by simp [S₂, ev, f₁])
      (by simp [S₁, ev, f₂])
  have hac : a ⊓ c = ⊥ :=
    inf_generateFrom_singleton_eq_bot (x₀ := f₀) (x₁ := f₁) (x₂ := f₂)
      (by simp [S₁, ev, f₀]) (by simp [S₃, ev, f₀]) (by simp [S₁, ev, f₁]) (by simp [S₃, ev, f₁])
      (by simp [S₁, ev, f₂])
  intro heq
  rw [hab, hac, sup_bot_eq] at heq
  rw [heq, MeasurableSpace.measurableSet_bot_iff] at hS₁_lhs
  rcases hS₁_lhs with h | h
  · have : f₀ ∈ S₁ := by simp [S₁, ev, f₀]
    rw [h] at this; exact this
  · have : f₂ ∉ S₁ := by simp [S₁, ev, f₂]
    exact this (h.symm ▸ mem_univ f₂)

end OMA.S_mo_89744.Proof

theorem OMA.solution : type_of% @OMA.S_mo_89744.main := by
  intro X _ _
  refine ⟨OMA.S_mo_89744.Proof.measurable_eval_germ_iff, ?_,
    OMA.S_mo_89744.Proof.germ_right_continuous,
    OMA.S_mo_89744.Proof.borel_eq_germ_top, ?_,
    OMA.S_mo_89744.Proof.nondistributive_borel⟩
  · refine ⟨⟨Equiv.ofBijective
      (fun D : Closeds X => (⟨germ D, ⟨D, rfl⟩⟩ : germFamily X))
      ⟨fun D₁ D₂ h => le_antisymm
          ((OMA.S_mo_89744.Proof.germ_le_iff D₁ D₂).mp (congrArg Subtype.val h).le)
          ((OMA.S_mo_89744.Proof.germ_le_iff D₂ D₁).mp (congrArg Subtype.val h).ge),
       fun ⟨_, D, rfl⟩ => ⟨D, rfl⟩⟩,
      fun {D₁ D₂} => OMA.S_mo_89744.Proof.germ_le_iff D₁ D₂⟩, fun _ => rfl⟩
  · intro M
    refine ⟨fun _ => MeasurableSpace.measurableSet_sInf, le_antisymm ?_ ?_⟩
    · exact sSup_le fun m hm E hE => MeasurableSpace.measurableSet_generateFrom ⟨m, hm, hE⟩
    · exact MeasurableSpace.generateFrom_le fun E ⟨m, hm, hE⟩ => le_sSup hm E hE
