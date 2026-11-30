import OMAStatements.S_mo_511530

open OMA.S_mo_511530
open scoped BigOperators

open MeasureTheory Set
open scoped Topology

noncomputable def affineDilation : Multiplicative ℝ ≃* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (2 * x.toAdd)
  invFun x := Multiplicative.ofAdd (x.toAdd / 2)
  left_inv x := by change 2 * x.toAdd / 2 = x.toAdd; ring
  right_inv x := by change 2 * (x.toAdd / 2) = x.toAdd; ring
  map_mul' x y := by change 2 * (x.toAdd + y.toAdd) = 2 * x.toAdd + 2 * y.toAdd; ring

noncomputable abbrev dilationPowers : Multiplicative ℤ →* MulAut (Multiplicative ℝ) :=
  zpowersHom _ affineDilation

noncomputable abbrev AffineGroup := Multiplicative ℝ ⋊[dilationPowers] Multiplicative ℤ

noncomputable instance : TopologicalSpace AffineGroup :=
  TopologicalSpace.induced (SemidirectProduct.equivProd (φ := dilationPowers)) inferInstance

noncomputable def affineProdHomeomorph :
    AffineGroup ≃ₜ Multiplicative ℝ × Multiplicative ℤ where
  toEquiv := SemidirectProduct.equivProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (by
    simp only [Function.comp_def]
    exact continuous_id)

lemma affineLeft_continuous : Continuous (SemidirectProduct.left : AffineGroup → Multiplicative ℝ) :=
  continuous_fst.comp affineProdHomeomorph.continuous

lemma affineRight_continuous : Continuous (SemidirectProduct.right : AffineGroup → Multiplicative ℤ) :=
  continuous_snd.comp affineProdHomeomorph.continuous

lemma continuous_dilation (n : Multiplicative ℤ) :
    Continuous (dilationPowers n : Multiplicative ℝ → Multiplicative ℝ) := by
  change Continuous (⇑(affineDilation ^ n.toAdd))
  have h (k : ℕ) : Continuous (⇑(affineDilation ^ k)) ∧
      Continuous (⇑((affineDilation⁻¹) ^ k)) := by
    induction k with
    | zero => simpa using continuous_id (X := Multiplicative ℝ)
    | succ k hk =>
      rw [pow_succ', pow_succ']
      exact ⟨(show Continuous (fun x : ℝ => 2 * x) by fun_prop).comp hk.1,
        (show Continuous (fun x : ℝ => x / 2) by fun_prop).comp hk.2⟩
  cases n.toAdd with
  | ofNat k => simpa using (h k).1
  | negSucc k => simpa [zpow_negSucc, inv_pow] using (h (k + 1)).2

lemma continuous_dilation_action :
    Continuous (fun p : Multiplicative ℤ × Multiplicative ℝ => dilationPowers p.1 p.2) := by
  rw [continuous_prod_of_discrete_left]
  exact continuous_dilation

instance : IsTopologicalGroup AffineGroup where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    refine Continuous.prodMk ?_ ?_
    · exact (affineLeft_continuous.comp continuous_fst).mul
        (continuous_dilation_action.comp ((affineRight_continuous.comp continuous_fst).prodMk
          (affineLeft_continuous.comp continuous_snd)))
    · exact (affineRight_continuous.comp continuous_fst).mul
        (affineRight_continuous.comp continuous_snd)
  continuous_inv := by
    apply continuous_induced_rng.mpr
    refine Continuous.prodMk ?_ affineRight_continuous.inv
    exact continuous_dilation_action.comp (affineRight_continuous.inv.prodMk affineLeft_continuous.inv)

instance : LocallyCompactSpace AffineGroup := affineProdHomeomorph.locallyCompactSpace_iff.mpr inferInstance
instance : T2Space AffineGroup := affineProdHomeomorph.isEmbedding.t2Space

noncomputable def DilationSubgroup : Subgroup AffineGroup := SemidirectProduct.inr.range

lemma dilationSubgroup_mem (g : AffineGroup) :
    g ∈ DilationSubgroup ↔ g.left = 1 := by
  constructor
  · rintro ⟨n, rfl⟩
    rfl
  · intro hg
    exact ⟨g.right, by ext <;> simp [hg]⟩

noncomputable def affineQuotientCoord : (AffineGroup ⧸ DilationSubgroup) ≃ₜ ℝ where
  toFun := Quotient.lift (fun g : AffineGroup => g.left.toAdd) (by
    intro a b hab
    have hq : (a : AffineGroup ⧸ DilationSubgroup) =
        (b : AffineGroup ⧸ DilationSubgroup) := Quotient.sound hab
    have hz : a⁻¹ * b ∈ DilationSubgroup := QuotientGroup.eq.mp hq
    have he : a * (a⁻¹ * b) = b := by simp
    apply congrArg Multiplicative.toAdd
    calc
      a.left = (a * (a⁻¹ * b)).left := by
        rw [SemidirectProduct.mul_left, (dilationSubgroup_mem _).mp hz, map_one, mul_one]
      _ = b.left := congrArg SemidirectProduct.left he)
  invFun x := ((SemidirectProduct.inl (Multiplicative.ofAdd x) : AffineGroup) :
    AffineGroup ⧸ DilationSubgroup)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h g =>
      apply QuotientGroup.eq.mpr
      change (SemidirectProduct.inl g.left : AffineGroup)⁻¹ * g ∈ DilationSubgroup
      have he : (SemidirectProduct.inl g.left : AffineGroup)⁻¹ * g =
          SemidirectProduct.inr g.right :=
        inv_mul_eq_of_eq_mul (SemidirectProduct.inl_left_mul_inr_right g).symm
      rw [he]
      exact ⟨g.right, rfl⟩
  right_inv _ := rfl
  continuous_toFun := continuous_coinduced_dom.mpr affineLeft_continuous
  continuous_invFun := continuous_quotient_mk'.comp
    (continuous_induced_rng.mpr (continuous_id.prodMk continuous_const))

lemma coord_translate (a : ℝ) (q : AffineGroup ⧸ DilationSubgroup) :
    affineQuotientCoord ((SemidirectProduct.inl (Multiplicative.ofAdd a) : AffineGroup) • q) =
      a + affineQuotientCoord q := by
  induction q using Quotient.inductionOn with
  | h g =>
    change a + (dilationPowers 1 g.left).toAdd = a + g.left.toAdd
    simp

lemma coord_double (q : AffineGroup ⧸ DilationSubgroup) :
    affineQuotientCoord ((SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) : AffineGroup) • q) =
      2 * affineQuotientCoord q := by
  induction q using Quotient.inductionOn with
  | h g =>
    change (1 * dilationPowers (Multiplicative.ofAdd 1) g.left).toAdd = 2 * g.left.toAdd
    simp [dilationPowers, zpowersHom, affineDilation]

lemma invariant_real_zero (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ]
    (ht : ∀ a : ℝ, ∀ s : Set ℝ, MeasurableSet s → μ ((fun x : ℝ => a + x) ⁻¹' s) = μ s)
    (hd : ∀ s : Set ℝ, MeasurableSet s → μ ((fun x : ℝ => 2 * x) ⁻¹' s) = μ s) :
    μ = 0 := by
  have hscale : μ (Ico (0 : ℝ) 1) = μ (Ico 0 2) := by
    have hp : (fun x : ℝ => 2 * x) ⁻¹' Ico 0 2 = Ico 0 1 := by
      ext x
      simp only [mem_preimage, mem_Ico]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [← hp]
    exact hd _ measurableSet_Ico
  have shift (a : ℝ) : μ (Ico (0 : ℝ) 1) = μ (Ico a (a + 1)) := by
    have hp : (fun x : ℝ => a + x) ⁻¹' Ico a (a + 1) = Ico 0 1 := by
      ext x
      simp
    rw [← hp]
    exact ht _ _ measurableSet_Ico
  have hu : Ico (0 : ℝ) 1 ∪ Ico 1 2 = Ico 0 2 := Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)
  have hdisj : Disjoint (Ico (0 : ℝ) 1) (Ico 1 2) := by
    rw [Set.disjoint_left]
    exact fun _ ha hb => (not_lt_of_ge hb.1) ha.2
  have hfin : μ (Ico (0 : ℝ) 1) ≠ ⊤ :=
    ne_of_lt ((measure_mono (Ico_subset_Icc_self : Ico (0 : ℝ) 1 ⊆ Icc 0 1)).trans_lt
      isCompact_Icc.measure_lt_top)
  rw [← hu, measure_union hdisj measurableSet_Ico,
    show (2 : ℝ) = 1 + 1 by norm_num, ← shift 1] at hscale
  have hz : μ (Ico (0 : ℝ) 1) = 0 := by
    apply (ENNReal.add_left_inj hfin).mp
    simpa only [zero_add] using hscale.symm
  apply Measure.measure_univ_eq_zero.mp
  rw [← iUnion_Ico_intCast (α := ℝ)]
  exact measure_iUnion_null fun n => (shift n).symm.trans hz

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511530.main) := by
  intro h
  have hclosed : IsClosed (DilationSubgroup : Set AffineGroup) := by
    convert isClosed_singleton.preimage affineLeft_continuous using 1
    ext g
    exact dilationSubgroup_mem g
  obtain ⟨e⟩ := h AffineGroup ⊤ DilationSubgroup (by simp) hclosed
  have hs : Subsingleton (InvariantRadon AffineGroup ⊤ DilationSubgroup) := by
    let : MeasurableSpace (AffineGroup ⧸ DilationSubgroup) := borel _
    let : BorelSpace (AffineGroup ⧸ DilationSubgroup) := ⟨rfl⟩
    let f := affineQuotientCoord.toMeasurableEquiv
    have hz (μ : InvariantRadon AffineGroup ⊤ DilationSubgroup) : μ.val = 0 := by
      let : Measure.Regular μ.val := μ.property.1
      let ν := μ.val.map f
      have : IsFiniteMeasureOnCompacts ν := by
        constructor
        intro K hK
        rw [f.map_apply]
        exact (affineQuotientCoord.isCompact_preimage.mpr hK).measure_lt_top
      have hz' : ν = 0 := by
        apply invariant_real_zero ν
        · intro a S hS
          rw [f.map_apply, f.map_apply]
          have H := μ.property.2.2 (SemidirectProduct.inl (Multiplicative.ofAdd a))
            (by simp) (f ⁻¹' S) (f.measurable hS)
          convert H using 2
          ext q
          change a + affineQuotientCoord q ∈ S ↔
            affineQuotientCoord (SemidirectProduct.inl (Multiplicative.ofAdd a) • q) ∈ S
          rw [coord_translate]
        · intro S hS
          rw [f.map_apply, f.map_apply]
          have H := μ.property.2.2 (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))
            (by simp) (f ⁻¹' S) (f.measurable hS)
          convert H using 2
          ext q
          change 2 * affineQuotientCoord q ∈ S ↔
            affineQuotientCoord (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) • q) ∈ S
          rw [coord_double]
      simpa [ν, Measure.map_map f.symm.measurable f.measurable] using
        congrArg (Measure.map f.symm) hz'
    exact ⟨fun a b => Subtype.ext ((hz a).trans (hz b).symm)⟩
  let : MeasurableSpace (AffineGroup ⧸ (⊤ : Subgroup AffineGroup)) := borel _
  let : BorelSpace (AffineGroup ⧸ (⊤ : Subgroup AffineGroup)) := ⟨rfl⟩
  let z : AffineGroup ⧸ (⊤ : Subgroup AffineGroup) := (1 : AffineGroup)
  have : Subsingleton (AffineGroup ⧸ (⊤ : Subgroup AffineGroup)) := by
    constructor
    intro a b
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b => exact QuotientGroup.eq.mpr (Subgroup.mem_top _)
  have : T2Space (AffineGroup ⧸ (⊤ : Subgroup AffineGroup)) := inferInstance
  have : TopologicalSpace.MetrizableSpace (AffineGroup ⧸ (⊤ : Subgroup AffineGroup)) := inferInstance
  let zero : InvariantRadon AffineGroup DilationSubgroup ⊤ :=
    ⟨0, inferInstance, inferInstance, by simp⟩
  let one : InvariantRadon AffineGroup DilationSubgroup ⊤ :=
    ⟨Measure.dirac z, inferInstance, inferInstance, by
      intro a ha s hs
      exact congrArg (Measure.dirac z) (show (fun x => a • x) ⁻¹' s = s by
        ext x
        change a • x ∈ s ↔ x ∈ s
        rw [Subsingleton.elim (a • x) x])⟩
  have he := congrArg Subtype.val (e.symm.injective (hs.elim (e.symm zero) (e.symm one)))
  have hm := congrArg (fun μ : Measure (AffineGroup ⧸ (⊤ : Subgroup AffineGroup)) => μ univ) he
  simp [zero, one] at hm
