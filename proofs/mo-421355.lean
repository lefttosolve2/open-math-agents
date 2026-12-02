import OMAStatements.S_mo_421355

namespace OMA.P_mo_421355

open OMA.S_mo_421355 MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

private lemma maximize {Y Z : Type} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (F : Z × Y → ℝ) (hF : Continuous F) :
    ∃ g : Z → Y, Measurable g ∧ ∀ z a, F (z,a) ≤ F (z,g z) := by
  classical
  letI : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  obtain ⟨q,hq,honto⟩ := exists_nat_bool_continuous_surjective_of_compact Y
  let p : cantorSet → Y := q ∘ cantorSetHomeomorphNatToBool
  have hp : Continuous p := hq.comp cantorSetHomeomorphNatToBool.continuous
  have hsur : Function.Surjective p := honto.comp cantorSetHomeomorphNatToBool.surjective
  let R : Set (Z × cantorSet) := {u | ∀ a : Y, F (u.1,a) ≤ F (u.1,p u.2)}
  have hR : IsClosed R := by
    simp only [R,Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le (hF.comp (continuous_fst.prodMk continuous_const))
      (hF.comp (continuous_fst.prodMk (hp.comp continuous_snd)))
  have choice (z : Z) : ∃ t : cantorSet, (z,t) ∈ R ∧
      ∀ b : cantorSet, (z,b) ∈ R → (t:ℝ) ≤ b := by
    let B := (fun t : cantorSet => (z,t)) ⁻¹' R
    have hc : IsCompact B := (hR.preimage (continuous_const.prodMk continuous_id)).isCompact
    have hn : B.Nonempty := by
      obtain ⟨a,_,ha⟩ := (isCompact_univ : IsCompact (univ : Set Y)).exists_isMaxOn
        univ_nonempty (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
      obtain ⟨t,ht⟩ := hsur a
      exact ⟨t,fun b => ht ▸ ha (mem_univ b)⟩
    exact hc.exists_isMinOn hn continuous_subtype_val.continuousOn
  choose t ht hmin using choice
  have hm : Measurable (fun z => (t z : ℝ)) := by
    apply measurable_of_Iic
    intro b
    let D := R ∩ {u : Z × cantorSet | (u.2:ℝ) ≤ b}
    have hD : IsClosed D := hR.inter (isClosed_le
      (continuous_subtype_val.comp continuous_snd) continuous_const)
    have he : (fun z => (t z : ℝ)) ⁻¹' Iic b = Prod.fst '' D := by
      ext z
      constructor
      · exact fun hz => ⟨(z,t z),⟨ht z,hz⟩,rfl⟩
      · rintro ⟨⟨z',w⟩,⟨hw,hle⟩,rfl⟩
        exact (hmin z' w hw).trans hle
    rw [he]
    exact (isClosedMap_fst_of_compactSpace _ hD).measurableSet
  exact ⟨p ∘ t,hp.measurable.comp hm.subtype_mk,ht⟩

private lemma extremes {d : ℕ} (A : Set (E d)) [CompactSpace A] [Nonempty A] :
    ∃ l h : E d → A, Measurable l ∧ Measurable h ∧
      ∀ y (a : A), ⟪(l y : E d),y⟫ ≤ ⟪(a:E d),y⟫ ∧ ⟪(a:E d),y⟫ ≤ ⟪(h y : E d),y⟫ := by
  let F : E d × A → ℝ := fun w => ⟪(w.2:E d),w.1⟫
  have hc : Continuous F := (continuous_subtype_val.comp continuous_snd).inner continuous_fst
  obtain ⟨h,hh,hmax⟩ := maximize F hc
  obtain ⟨l,hl,hmin⟩ := maximize (fun w => -F w) hc.neg
  exact ⟨l,h,hl,hh,fun y a => ⟨neg_le_neg_iff.mp (hmin y a),hmax y a⟩⟩

private lemma capture {d : ℕ} {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (A : Set (E d)) (hA : IsCompact A) [Nonempty A]
    (v : X → E d) (hv : Integrable v μ) (hvm : Measurable v)
    (f : ℕ → X → A) (hf : ∀ n, Measurable (f n)) :
    ∃ D : Set ℝ, IsCompact D ∧
      (∀ n, (∫ x, ⟪(f n x : E d),v x⟫ ∂μ) ∈ D) ∧
      ∀ s ∈ D, ∃ g : X → A, Measurable g ∧ s = ∫ x, ⟪(g x : E d),v x⟫ ∂μ := by
  classical
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  obtain ⟨lo,hi,hlo,hhi,horder⟩ := extremes A
  obtain ⟨e,he⟩ := exists_measurableEmbedding_real (ℕ → A)
  let seq (x : X) (n : ℕ) := f n x
  let code (x : X) := Real.sigmoid (e (seq x))
  have hc : Measurable code :=
    continuous_sigmoid.measurable.comp (he.measurable.comp (measurable_pi_lambda _ hf))
  let K : Set ℝ := {b | 0 < μ {x | code x = b}}
  have hK : K.Countable := Measure.countable_meas_level_set_pos hc
  letI : Countable K := hK.to_subtype
  let P := (K → A) × unitInterval
  let extend (g : K → A) : ℝ → A :=
    Function.extend Subtype.val g (fun _ => Classical.choice (inferInstance : Nonempty A))
  have hme (g) : Measurable (extend g) := (MeasurableEmbedding.subtype_coe hK.measurableSet
    ).measurable_extend (measurable_of_countable g) measurable_const
  have hval (g) (k : K) : extend g k.val = g k := Subtype.val_injective.extend_apply _ _ _
  let W (p : P) (x : X) : A :=
    if code x ∈ K then extend p.1 (code x)
    else if code x ≤ (p.2:ℝ) then hi (v x) else lo (v x)
  have hmW (p : P) : Measurable (W p) :=
    Measurable.ite (hc hK.measurableSet) ((hme _).comp hc) (Measurable.ite
      (measurableSet_le hc measurable_const) (hhi.comp hvm) (hlo.comp hvm))
  obtain ⟨a,_,hbig⟩ := (isCompact_univ : IsCompact (univ : Set A)).exists_isMaxOn
    univ_nonempty (continuous_norm.comp continuous_subtype_val).continuousOn
  let bound (x : X) := ‖(a:E d)‖ * ‖v x‖
  have hbound : Integrable bound μ := hv.norm.const_mul _
  have hb (z : A) (x : X) : ‖⟪(z:E d),v x⟫‖ ≤ bound x :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbig (mem_univ z)) (norm_nonneg _))
  let pay (g : X → A) (x : X) := ⟪(g x : E d),v x⟫
  have hpay {g : X → A} (hg : Measurable g) : Measurable (pay g) :=
    (measurable_subtype_coe.comp hg).inner hvm
  have hInt {g : X → A} (hg : Measurable g) : Integrable (pay g) μ :=
    hbound.mono' (hpay hg).aestronglyMeasurable (ae_of_all _ fun x => hb _ x)
  let Φ (p : P) := ∫ x, pay (W p) x ∂μ
  have hnull (b : ℝ) : ∀ᵐ x ∂μ, code x ∈ K ∨ code x ≠ b := by
    by_cases hk : b ∈ K
    · apply ae_of_all
      intro x
      by_cases h : code x = b
      · exact Or.inl (h.symm ▸ hk)
      · exact Or.inr h
    · have hz : μ {x | code x = b} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hk)
      have hne : ∀ᵐ x ∂μ, code x ≠ b := by simpa [ae_iff] using hz
      filter_upwards [hne] with x hx using Or.inr hx
  have hcont : Continuous Φ := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun q : P => (hpay (hmW q)).aestronglyMeasurable)
      (Eventually.of_forall fun q : P => ae_of_all _ fun x => hb (W q x) x) hbound
    filter_upwards [hnull (p.2:ℝ)] with x hx
    have hact : ContinuousAt (fun q : P => W q x) p := by
      by_cases ha : code x ∈ K
      · have hh (q : P) : W q x = q.1 ⟨code x,ha⟩ := by
          simpa only [W,if_pos ha] using hval q.1 ⟨code x,ha⟩
        simp_rw [hh]
        exact ((continuous_apply _).comp continuous_fst).continuousAt
      · have hne := hx.resolve_left ha
        have htime : Continuous (fun q : P => (q.2:ℝ)) :=
          continuous_subtype_val.comp continuous_snd
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · apply (continuousAt_const : ContinuousAt (fun _ : P => hi (v x)) p).congr_of_eventuallyEq
          filter_upwards [htime.continuousAt.tendsto.eventually (eventually_gt_nhds hlt)] with q hq
          simp [W,ha,hq.le,hlt.le]
        · apply (continuousAt_const : ContinuousAt (fun _ : P => lo (v x)) p).congr_of_eventuallyEq
          filter_upwards [htime.continuousAt.tendsto.eventually (eventually_lt_nhds hgt)] with q hq
          simp [W,ha,hq.not_ge,hgt.not_ge]
    exact ((continuous_subtype_val.continuousAt.comp hact).inner continuousAt_const).tendsto
  refine ⟨range Φ,isCompact_range hcont,?_,?_⟩
  · intro n
    have existsX (k : K) : ∃ x, code x = k.val := by
      by_contra! hn
      have he : {x | code x = k.val} = ∅ := by ext x; simp [hn]
      have hpos := k.property
      change 0 < μ {x | code x = k.val} at hpos
      simp [he] at hpos
    choose pick hpick using existsX
    let g (k : K) := f n (pick k)
    have hagree (x : X) (hx : code x ∈ K) : extend g (code x) = f n x := by
      rw [hval g ⟨code x,hx⟩]
      exact congrFun (he.injective (Real.sigmoid_injective (hpick ⟨code x,hx⟩))) n
    let J (t : unitInterval) := Φ (g,t)
    have hJ : Continuous J := hcont.comp (continuous_const.prodMk continuous_id)
    have hbr (x : X) : pay (W (g,0)) x ≤ pay (f n) x ∧ pay (f n) x ≤ pay (W (g,1)) x := by
      by_cases hk : code x ∈ K
      · simp [pay,W,hk,hagree _ hk]
      · have h0 : 0 < code x := Real.sigmoid_pos _
        have h1 : code x ≤ 1 := Real.sigmoid_le_one _
        simpa [pay,W,hk,h0.not_ge,h1] using horder (v x) (f n x)
    obtain ⟨t,ht⟩ := intermediate_value_univ 0 1 hJ
      ⟨integral_mono (hInt (hmW (g,0))) (hInt (hf n)) (fun x => (hbr x).1),
       integral_mono (hInt (hf n)) (hInt (hmW (g,1))) (fun x => (hbr x).2)⟩
    exact ⟨(g,t),ht⟩
  · rintro _ ⟨p,rfl⟩
    exact ⟨W p,hmW p,rfl⟩

end OMA.P_mo_421355

open OMA.S_mo_421355 OMA.P_mo_421355 MeasureTheory Set
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_421355.main := by
  classical
  intro d X _ μ _ A hA v hv
  apply IsSeqCompact.isCompact
  intro u hu
  choose f hf he using hu
  obtain ⟨x₀,_⟩ := nonempty_of_measure_ne_zero (by simp : μ univ ≠ 0)
  haveI : Nonempty A := ⟨f 0 x₀⟩
  let w := hv.aestronglyMeasurable.mk v
  let g (n : ℕ) := (hf n).mk (f n)
  have hw : v =ᵐ[μ] w := hv.aestronglyMeasurable.ae_eq_mk
  have hg (n) : f n =ᵐ[μ] g n := (hf n).ae_eq_mk
  obtain ⟨D,hD,hmem,hrep⟩ := capture μ A hA w (hv.congr hw)
    hv.aestronglyMeasurable.measurable_mk g (fun n => (hf n).measurable_mk)
  have huD (n) : u n ∈ D := by
    rw [he n]
    have heq : (∫ x, ⟪(f n x : E d),v x⟫ ∂μ) = ∫ x, ⟪(g n x : E d),w x⟫ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hw,hg n] with x h1 h2
      rw [h1,h2]
    rw [heq]
    exact hmem n
  obtain ⟨a,ha,φ,hφ,hlim⟩ := hD.tendsto_subseq huD
  obtain ⟨b,hb,hval⟩ := hrep a ha
  refine ⟨a,⟨b,hb.aemeasurable,hval.trans (integral_congr_ae ?_)⟩,φ,hφ,hlim⟩
  filter_upwards [hw] with x hx
  rw [hx]
