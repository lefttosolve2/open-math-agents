import OMAStatements.S_mo_511530

/-!
# Counterexample to equivalence of invariant Radon measures on homogeneous spaces

We disprove `OMA.S_mo_511530.main` using the 2-dimensional affine group `Aff = ℝ ⋉ ℝ`
(isomorphic to `ℝ_{>0} ⋉ ℝ` via `s ↦ exp s`), with `A = ⊤` (the full group `Aff`) and
`B = {(s, 0) | s : ℝ}` (the dilation subgroup):
- Every `A`-invariant Radon measure on `Aff ⧸ B ≅ ℝ` is `0` because translation invariance
  and dilation by `2` force `μ(Ico 0 1) = μ(Ico 0 2) = 2 * μ(Ico 0 1) < ⊤`.
- On `Aff ⧸ A`, which is a singleton, both `0` and `Measure.dirac 1` are `B`-invariant Radon
  measures, so `InvariantRadon Aff A B` cannot be in bijection with `InvariantRadon Aff B A`.
-/

namespace OMA.P_mo_511530

open MeasureTheory Set
open scoped ENNReal
open OMA.S_mo_511530

/-- The connected `ax + b` group parameterized on `ℝ × ℝ` via `(s, x) ↦ (exp s, x)`. -/
def Aff : Type := ℝ × ℝ

instance : TopologicalSpace Aff := inferInstanceAs (TopologicalSpace (ℝ × ℝ))
instance : T2Space Aff := inferInstanceAs (T2Space (ℝ × ℝ))
instance : LocallyCompactSpace Aff := inferInstanceAs (LocallyCompactSpace (ℝ × ℝ))

private def mkAff (s x : ℝ) : Aff := (s, x)

noncomputable instance : Group Aff where
  one := ((0 : ℝ), (0 : ℝ))
  mul p q := (p.1 + q.1, p.2 + Real.exp p.1 * q.2)
  inv p := (-p.1, -(Real.exp (-p.1) * p.2))
  mul_assoc a b c := by
    apply Prod.ext
    · change (a.1 + b.1) + c.1 = a.1 + (b.1 + c.1); ring
    · change (a.2 + Real.exp a.1 * b.2) + Real.exp (a.1 + b.1) * c.2 =
        a.2 + Real.exp a.1 * (b.2 + Real.exp b.1 * c.2)
      rw [Real.exp_add]; ring
  one_mul a := by
    apply Prod.ext
    · change (0 : ℝ) + a.1 = a.1; ring
    · change (0 : ℝ) + Real.exp 0 * a.2 = a.2
      rw [Real.exp_zero]; ring
  mul_one a := by
    apply Prod.ext
    · change a.1 + (0 : ℝ) = a.1; ring
    · change a.2 + Real.exp a.1 * (0 : ℝ) = a.2; ring
  inv_mul_cancel a := by
    apply Prod.ext
    · change -a.1 + a.1 = (0 : ℝ); ring
    · change -(Real.exp (-a.1) * a.2) + Real.exp (-a.1) * a.2 = (0 : ℝ); ring

instance : IsTopologicalGroup Aff where
  continuous_mul := by
    change Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      (z.1.1 + z.2.1, z.1.2 + Real.exp z.1.1 * z.2.2))
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_fst.comp continuous_fst).add (continuous_fst.comp continuous_snd)
    · exact (continuous_snd.comp continuous_fst).add
        ((Real.continuous_exp.comp (continuous_fst.comp continuous_fst)).mul
          (continuous_snd.comp continuous_snd))
  continuous_inv := by
    change Continuous (fun p : ℝ × ℝ => (-p.1, -(Real.exp (-p.1) * p.2)))
    refine Continuous.prodMk continuous_fst.neg ?_
    exact ((Real.continuous_exp.comp continuous_fst.neg).mul continuous_snd).neg

/-- The dilation subgroup `{(s, 0) | s : ℝ}` of `Aff`. -/
def dilationSubgroup : Subgroup Aff where
  carrier := {p : Aff | p.2 = 0}
  one_mem' := rfl
  mul_mem' := fun {p q} hp hq => by
    change p.2 + Real.exp p.1 * q.2 = 0
    rw [hp, hq, mul_zero, add_zero]
  inv_mem' := fun {p} hp => by
    change -(Real.exp (-p.1) * p.2) = 0
    rw [hp, mul_zero, neg_zero]

private lemma dilationSubgroup_isClosed : IsClosed (dilationSubgroup : Set Aff) := by
  change IsClosed {p : ℝ × ℝ | p.2 = 0}
  exact isClosed_singleton.preimage continuous_snd

private lemma quotient_top_subsingleton : Subsingleton (Aff ⧸ (⊤ : Subgroup Aff)) := by
  refine ⟨fun x y => ?_⟩
  induction x using QuotientGroup.induction_on with
  | H a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
      rw [QuotientGroup.eq]
      exact Subgroup.mem_top _

private lemma invariantRadon_top_nontrivial :
    ∃ μ₁ μ₂ : InvariantRadon Aff dilationSubgroup ⊤, μ₁ ≠ μ₂ := by
  let _ms : MeasurableSpace (Aff ⧸ (⊤ : Subgroup Aff)) := borel (Aff ⧸ (⊤ : Subgroup Aff))
  have _bs : BorelSpace (Aff ⧸ (⊤ : Subgroup Aff)) := ⟨rfl⟩
  have _sub : Subsingleton (Aff ⧸ (⊤ : Subgroup Aff)) := quotient_top_subsingleton
  have hzero_reg : (0 : Measure (Aff ⧸ (⊤ : Subgroup Aff))).Regular := Measure.Regular.zero
  have hzero_ireg : (0 : Measure (Aff ⧸ (⊤ : Subgroup Aff))).InnerRegular :=
    ⟨fun _ _ _ hr => (not_lt_zero hr).elim⟩
  have hzero_inv : ∀ a ∈ dilationSubgroup, ∀ s : Set (Aff ⧸ (⊤ : Subgroup Aff)),
      MeasurableSet s → (0 : Measure _) ((fun x => a • x) ⁻¹' s) = 0 := fun _ _ _ _ => rfl
  have hcases : ∀ S : Set (Aff ⧸ (⊤ : Subgroup Aff)), S = Set.univ ∨ S = ∅ := by
    intro S
    by_cases hne : S.Nonempty
    · exact Or.inl (Set.eq_univ_iff_forall.mpr fun x =>
        Subsingleton.elim x hne.choose ▸ hne.choose_spec)
    · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp hne)
  have hdirac_reg : (Measure.dirac (1 : Aff ⧸ (⊤ : Subgroup Aff))).Regular :=
    { lt_top_of_isCompact := fun _ _ => measure_lt_top _ _
      outerRegular := by
        intro A _ r hr
        rcases hcases A with rfl | rfl
        · exact ⟨Set.univ, Set.Subset.refl _, isOpen_univ, hr⟩
        · exact ⟨∅, Set.Subset.refl _, isOpen_empty, hr⟩
      innerRegular := by
        intro U _ r hr
        rcases hcases U with rfl | rfl
        · exact ⟨Set.univ, Set.Subset.refl _, isCompact_univ, hr⟩
        · simp at hr }
  have hdirac_ireg : (Measure.dirac (1 : Aff ⧸ (⊤ : Subgroup Aff))).InnerRegular := by
    refine ⟨fun A _ r hr => ?_⟩
    rcases hcases A with rfl | rfl
    · exact ⟨Set.univ, Set.Subset.refl _, isCompact_univ, hr⟩
    · simp at hr
  have hdirac_inv : ∀ a ∈ dilationSubgroup, ∀ s : Set (Aff ⧸ (⊤ : Subgroup Aff)),
      MeasurableSet s →
        Measure.dirac (1 : Aff ⧸ (⊤ : Subgroup Aff)) ((fun x => a • x) ⁻¹' s) =
          Measure.dirac (1 : Aff ⧸ (⊤ : Subgroup Aff)) s := by
    intro a _ s _
    have hid : (fun x : Aff ⧸ (⊤ : Subgroup Aff) => a • x) = id := by
      ext x; exact Subsingleton.elim _ _
    rw [hid, Set.preimage_id]
  refine ⟨⟨0, hzero_reg, hzero_ireg, hzero_inv⟩,
    ⟨Measure.dirac 1, hdirac_reg, hdirac_ireg, hdirac_inv⟩, ?_⟩
  intro heq
  have hval := congrArg (fun ν : InvariantRadon Aff dilationSubgroup ⊤ => ν.1 Set.univ) heq
  simp at hval

private noncomputable def qMap (r : ℝ) : Aff ⧸ dilationSubgroup :=
  QuotientGroup.mk (mkAff 0 r)

private noncomputable def pMap : Aff ⧸ dilationSubgroup → ℝ :=
  Quotient.lift (Prod.snd : Aff → ℝ) fun a b h => by
    have hmem : a⁻¹ * b ∈ dilationSubgroup := (QuotientGroup.leftRel_apply).mp h
    change -(Real.exp (-a.1) * a.2) + Real.exp (-a.1) * b.2 = 0 at hmem
    have hmul : Real.exp (-a.1) * (b.2 - a.2) = 0 := by linarith
    have hexp : Real.exp (-a.1) ≠ 0 := (Real.exp_pos _).ne'
    have hsub := (mul_eq_zero.mp hmul).resolve_left hexp
    linarith

private lemma pMap_qMap (r : ℝ) : pMap (qMap r) = r := rfl

private lemma qMap_pMap (x : Aff ⧸ dilationSubgroup) : qMap (pMap x) = x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    change QuotientGroup.mk (mkAff 0 g.2) = QuotientGroup.mk g
    rw [QuotientGroup.eq]
    change -(Real.exp (-0) * g.2) + Real.exp (-0) * g.2 = 0
    ring

private noncomputable def affQuotHomeo : ℝ ≃ₜ Aff ⧸ dilationSubgroup where
  toFun := qMap
  invFun := pMap
  left_inv := pMap_qMap
  right_inv := qMap_pMap
  continuous_toFun := by
    change Continuous (fun r : ℝ => QuotientGroup.mk (mkAff 0 r))
    exact continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := by
    unfold pMap
    exact Continuous.quotient_lift (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ)) _

private lemma smul_qMap (s t r : ℝ) :
    mkAff s t • qMap r = qMap (t + Real.exp s * r) := by
  change QuotientGroup.mk (mkAff s t * mkAff 0 r) =
    QuotientGroup.mk (mkAff 0 (t + Real.exp s * r))
  rw [QuotientGroup.eq]
  change -(Real.exp (-(s + 0)) * (t + Real.exp s * r)) +
    Real.exp (-(s + 0)) * (t + Real.exp s * r) = 0
  ring

private lemma invariantRadon_subsingleton :
    Subsingleton (InvariantRadon Aff ⊤ dilationSubgroup) := by
  let _ms : MeasurableSpace (Aff ⧸ dilationSubgroup) := borel (Aff ⧸ dilationSubgroup)
  have _bs : BorelSpace (Aff ⧸ dilationSubgroup) := ⟨rfl⟩
  refine ⟨fun μ₁ μ₂ => ?_⟩
  have hzero : ∀ ν : InvariantRadon Aff ⊤ dilationSubgroup, ν.1 = 0 := by
    intro ν
    have _reg : ν.1.Regular := ν.2.1
    let K₀ : Set (Aff ⧸ dilationSubgroup) := qMap '' Set.Icc (0 : ℝ) 1
    let U₀ : Set (Aff ⧸ dilationSubgroup) := qMap '' Set.Ico (0 : ℝ) 1
    let U₁₂ : Set (Aff ⧸ dilationSubgroup) := qMap '' Set.Ico (1 : ℝ) 2
    let U₂ : Set (Aff ⧸ dilationSubgroup) := qMap '' Set.Ico (0 : ℝ) 2
    have hq_inj : Function.Injective qMap := affQuotHomeo.injective
    have hq_surj : Function.Surjective qMap := affQuotHomeo.surjective
    have hIco_meas : ∀ a b : ℝ, a < b → MeasurableSet (qMap '' Set.Ico a b) := by
      intro a b hab
      have heq : Set.Ico a b = Set.Ioo a b ∪ {a} := by
        ext x
        simp only [Set.mem_Ico, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          rcases eq_or_lt_of_le h1 with hax | hlt
          · exact Or.inr hax.symm
          · exact Or.inl ⟨hlt, h2⟩
        · rintro (⟨h1, h2⟩ | hax)
          · exact ⟨h1.le, h2⟩
          · rw [hax]; exact ⟨le_refl a, hab⟩
      rw [heq, Set.image_union, Set.image_singleton]
      have hopen : IsOpen (qMap '' Set.Ioo a b) := affQuotHomeo.isOpen_image.mpr isOpen_Ioo
      have hclosed : IsClosed ({qMap a} : Set (Aff ⧸ dilationSubgroup)) := by
        simpa [affQuotHomeo, Set.image_singleton] using
          affQuotHomeo.isClosed_image.mpr (isClosed_singleton (x := a))
      exact hopen.measurableSet.union hclosed.measurableSet
    have hK₀_comp : IsCompact K₀ := isCompact_Icc.image affQuotHomeo.continuous
    have hU₀_lt : ν.1 U₀ < ⊤ := by
      have hsub : U₀ ⊆ K₀ := Set.image_mono Set.Ico_subset_Icc_self
      exact (measure_mono hsub).trans_lt hK₀_comp.measure_lt_top
    have hU₂_split : U₂ = U₀ ∪ U₁₂ := by
      dsimp [U₂, U₀, U₁₂]
      rw [← Set.image_union]
      congr 1
      exact (Set.Ico_union_Ico_eq_Ico (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)).symm
    have hU₀_disj : Disjoint U₀ U₁₂ := by
      dsimp [U₀, U₁₂]
      rw [Set.disjoint_iff_inter_eq_empty, ← Set.image_inter hq_inj]
      have hinter : Set.Ico (0 : ℝ) 1 ∩ Set.Ico (1 : ℝ) 2 = ∅ := by
        ext r
        simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, h2⟩, ⟨h3, _⟩⟩
        linarith
      rw [hinter, Set.image_empty]
    have hU₂_add : ν.1 U₂ = ν.1 U₀ + ν.1 U₁₂ := by
      rw [hU₂_split]
      exact measure_union hU₀_disj (hIco_meas 1 2 (by norm_num))
    have htrans_pre : (fun x : Aff ⧸ dilationSubgroup => mkAff 0 1 • x) ⁻¹' U₁₂ = U₀ := by
      ext x
      obtain ⟨r, rfl⟩ := hq_surj x
      simp only [Set.mem_preimage, smul_qMap, Real.exp_zero, one_mul, U₁₂, U₀,
        hq_inj.mem_set_image, Set.mem_Ico]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hU₀_eq_U₁₂ : ν.1 U₀ = ν.1 U₁₂ := by
      rw [← htrans_pre]
      exact ν.2.2.2 (mkAff 0 1) trivial U₁₂ (hIco_meas 1 2 (by norm_num))
    have hdil_pre : (fun x : Aff ⧸ dilationSubgroup => mkAff (Real.log 2) 0 • x) ⁻¹' U₂ = U₀ := by
      ext x
      obtain ⟨r, rfl⟩ := hq_surj x
      simp only [Set.mem_preimage, smul_qMap, Real.exp_log (by norm_num : (0 : ℝ) < 2), zero_add,
        U₂, U₀, hq_inj.mem_set_image, Set.mem_Ico]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hU₀_eq_U₂ : ν.1 U₀ = ν.1 U₂ := by
      rw [← hdil_pre]
      exact ν.2.2.2 (mkAff (Real.log 2) 0) trivial U₂ (hIco_meas 0 2 (by norm_num))
    have hsum_eq : ν.1 U₀ + ν.1 U₀ = ν.1 U₀ := by
      have h2 := hU₂_add
      rw [← hU₀_eq_U₁₂, ← hU₀_eq_U₂] at h2
      exact h2.symm
    have hU₀_zero : ν.1 U₀ = 0 := by
      have hreal : (ν.1 U₀).toReal + (ν.1 U₀).toReal = (ν.1 U₀).toReal := by
        rw [← ENNReal.toReal_add hU₀_lt.ne hU₀_lt.ne, hsum_eq]
      have hrz : (ν.1 U₀).toReal = 0 := by linarith
      exact ((ENNReal.toReal_eq_zero_iff _).mp hrz).resolve_right hU₀_lt.ne
    have huniv_cov : (Set.univ : Set (Aff ⧸ dilationSubgroup)) =
        ⋃ n : ℤ, qMap '' Set.Ico (n : ℝ) (n + 1) := by
      ext x
      simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
      obtain ⟨r, rfl⟩ := hq_surj x
      refine ⟨⌊r⌋, r, ⟨Int.floor_le r, Int.lt_floor_add_one r⟩, rfl⟩
    have hnull_n : ∀ n : ℤ, ν.1 (qMap '' Set.Ico (n : ℝ) (n + 1)) = 0 := by
      intro n
      let Uₙ := qMap '' Set.Ico (n : ℝ) (n + 1)
      have hpre : (fun x : Aff ⧸ dilationSubgroup => mkAff 0 (n : ℝ) • x) ⁻¹' Uₙ = U₀ := by
        ext x
        obtain ⟨r, rfl⟩ := hq_surj x
        simp only [Set.mem_preimage, smul_qMap, Real.exp_zero, one_mul, Uₙ, U₀,
          hq_inj.mem_set_image, Set.mem_Ico]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [← hU₀_zero, ← hpre]
      exact (ν.2.2.2 (mkAff 0 (n : ℝ)) trivial Uₙ (hIco_meas (n : ℝ) (n + 1) (by linarith))).symm
    have huniv_zero : ν.1 Set.univ = 0 := by
      rw [huniv_cov]
      exact measure_iUnion_null hnull_n
    exact Measure.measure_univ_eq_zero.mp huniv_zero
  exact Subtype.ext ((hzero μ₁).trans (hzero μ₂).symm)

theorem disproof : ¬ (type_of% @OMA.S_mo_511530.main) := by
  intro hmain
  obtain ⟨e⟩ := hmain Aff ⊤ dilationSubgroup isClosed_univ dilationSubgroup_isClosed
  obtain ⟨μ₁, μ₂, hne⟩ := invariantRadon_top_nontrivial
  have _sub : Subsingleton (InvariantRadon Aff ⊤ dilationSubgroup) := invariantRadon_subsingleton
  exact hne (e.symm.injective.subsingleton.elim μ₁ μ₂)

end OMA.P_mo_511530

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511530.main) :=
  OMA.P_mo_511530.disproof
