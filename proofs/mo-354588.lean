import OMAStatements.S_mo_354588
namespace ResidueCounter
def K : Type := RatFunc ℂ
noncomputable instance : Field K := inferInstanceAs (Field (RatFunc ℂ))
noncomputable instance : Algebra ℂ K := by
  with_unfolding_all
    exact (RatFunc.C : ℂ →+* RatFunc ℂ).toAlgebra
abbrev B := PowerSeries K
noncomputable def R : Subring B :=
  (algebraMap ℂ K).range.comap (PowerSeries.constantCoeff (R := K))
noncomputable abbrev A := R
noncomputable def inc : A →+* B := R.subtype
noncomputable def constants : ℂ ≃+* (algebraMap ℂ K).range :=
  RingEquiv.ofLeftInverse (Function.leftInverse_invFun (algebraMap ℂ K).injective)
noncomputable def rawCoeff : A →+* (algebraMap ℂ K).range :=
  ((PowerSeries.constantCoeff (R := K)).comp inc).codRestrict _ (fun a => a.property)
noncomputable def coeffA : A →+* ℂ := constants.symm.toRingHom.comp rawCoeff

lemma coeffA_spec (a : A) : algebraMap ℂ K (coeffA a) = PowerSeries.constantCoeff (a : B) := by
  exact congrArg Subtype.val (constants.apply_symm_apply (rawCoeff a))

lemma lift_unit (x : B) (hx : x ∈ R) (hu : IsUnit x) : IsUnit (⟨x,hx⟩ : A) := by
  obtain ⟨c,hc⟩ := hx
  have hi : x⁻¹ ∈ R := by
    refine ⟨c⁻¹,?_⟩
    rw [PowerSeries.constantCoeff_inv,←hc,map_inv₀]
  have hne : PowerSeries.constantCoeff x ≠ 0 :=
    isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp hu)
  refine ⟨⟨⟨x,⟨c,hc⟩⟩,⟨x⁻¹,hi⟩,?_,?_⟩,rfl⟩
  · exact Subtype.ext (PowerSeries.mul_inv_cancel x hne)
  · exact Subtype.ext (PowerSeries.inv_mul_cancel x hne)

noncomputable instance : IsLocalRing A := R.isLocalRing_of_unit lift_unit
noncomputable instance : IsLocalHom inc := ⟨fun a h => lift_unit a.val a.property h⟩

lemma integral_constant {b : B} (hb : IsIntegral A b) :
    ∃ c : ℂ, algebraMap ℂ K c = PowerSeries.constantCoeff b := by
  have hcomm : (algebraMap ℂ K).comp coeffA = (PowerSeries.constantCoeff (R := K)).comp inc := by
    ext a
    exact coeffA_spec a
  have hi : IsIntegral ℂ (PowerSeries.constantCoeff b) :=
    hb.map_of_comp_eq coeffA (PowerSeries.constantCoeff (R := K)) hcomm
  let L := integralClosure ℂ K
  obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := L)).2
    (⟨PowerSeries.constantCoeff b,hi⟩ : L)
  exact ⟨c,congrArg Subtype.val hc⟩

lemma normal_from_embedding {L F : Type} [Field L] [Field F]
    [Algebra A L] [IsFractionRing A L] [Algebra B F] [IsFractionRing B F]
    (g : L →+* F) (hcomm : g.comp (algebraMap A L) = (algebraMap B F).comp inc) :
    IsIntegrallyClosed A := by
  apply (isIntegrallyClosed_iff L).mpr
  intro x hx
  have hi : IsIntegral B (g x) := by
    have hi := (show (algebraMap A L).IsIntegralElem x from hx).map g
    rw [hcomm] at hi
    exact hi.of_comp
  obtain ⟨b,hb⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed B) hi
  have hbint : IsIntegral A b := by
    have hm : ((algebraMap B F).comp inc).IsIntegralElem (algebraMap B F b) := by
      rw [hb,←hcomm]
      exact (show (algebraMap A L).IsIntegralElem x from hx).map g
    exact RingHom.IsIntegralElem.of_map (f := inc) (g := algebraMap B F)
      (IsFractionRing.injective B F) hm
  let a : A := ⟨b,integral_constant hbint⟩
  refine ⟨a,g.injective ?_⟩
  exact (RingHom.congr_fun hcomm a).trans hb

lemma extension_surjective {L F : Type} [Field L] [Field F]
    [Algebra A L] [IsFractionRing A L] [Algebra B F] [IsFractionRing B F]
    (g : L →+* F) (hcomm : g.comp (algebraMap A L) = (algebraMap B F).comp inc) :
    Function.Surjective g := by
  intro z
  obtain ⟨b,c,hc,he⟩ := IsFractionRing.div_surjective B z
  let a : A := ⟨PowerSeries.X*b,⟨0,by simp⟩⟩
  let d : A := ⟨PowerSeries.X*c,⟨0,by simp⟩⟩
  refine ⟨algebraMap A L a / algebraMap A L d,?_⟩
  have hg (a : A) : g (algebraMap A L a) = algebraMap B F (inc a) := RingHom.congr_fun hcomm a
  rw [map_div₀,hg,hg]
  change algebraMap B F (PowerSeries.X*b) / algebraMap B F (PowerSeries.X*c) = z
  have hX : algebraMap B F PowerSeries.X ≠ 0 := by
    exact (map_ne_zero_iff (algebraMap B F) (IsFractionRing.injective B F)).mpr (by simp)
  have hC : algebraMap B F c ≠ 0 := by
    exact (map_ne_zero_iff (algebraMap B F) (IsFractionRing.injective B F)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hc)
  rw [←he,map_mul,map_mul]
  field_simp [hX,hC] <;> ring

noncomputable def residueB : IsLocalRing.ResidueField B ≃+* K :=
  PowerSeries.residueFieldOfPowerSeries

lemma residueB_coeff (b : B) : residueB (IsLocalRing.residue B b) = PowerSeries.constantCoeff b := by
  change (RingHom.quotientKerEquivOfSurjective (PowerSeries.constantCoeff_surj (R := K)))
    (Ideal.quotEquivOfEq (PowerSeries.ker_coeff_eq_max_ideal (k := K)).symm
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) b)) = _
  rw [Ideal.quotEquivOfEq_mk]
  rfl

lemma X_not_constant (c : ℂ) : algebraMap ℂ K c ≠ (RatFunc.X : RatFunc ℂ) := by
  change (RatFunc.C c : RatFunc ℂ) ≠ RatFunc.X
  intro h
  have hp : Polynomial.C c = (Polynomial.X : Polynomial ℂ) := by
    apply IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
    simpa only [RatFunc.algebraMap_C,RatFunc.algebraMap_X] using h
  have hh := congrArg (fun p : Polynomial ℂ => p.coeff 1) hp
  norm_num at hh

lemma residue_not_surjective : ¬ Function.Surjective (IsLocalRing.ResidueField.map inc) := by
  let t : K := RatFunc.X
  intro hs
  obtain ⟨r,hr⟩ := hs (residueB.symm t)
  obtain ⟨a,rfl⟩ := IsLocalRing.residue_surjective r
  have h : PowerSeries.constantCoeff (a : B) = t := by
    calc
      _ = residueB (residueB.symm t) := by
        simpa only [IsLocalRing.ResidueField.map_residue,residueB_coeff,inc,Subring.subtype_apply] using congrArg residueB hr
      _ = t := residueB.apply_symm_apply t
  obtain ⟨c,hc⟩ := a.property
  exact X_not_constant c (hc.trans h)

noncomputable def degree {k L : Type} [Field k] [Field L] (f : k →+* L) : Cardinal :=
  letI := f.toAlgebra
  Module.rank k L

lemma degree_one_of_bijective {k L : Type} [Field k] [Field L] (f : k →+* L)
    (hf : Function.Bijective f) : degree f = 1 := by
  letI := f.toAlgebra
  exact Module.rank_of_bijective_algebraMap hf

lemma surjective_of_degree_le_one {k L : Type} [Field k] [Field L] (f : k →+* L)
    (h : degree f ≤ 1) : Function.Surjective f := by
  letI := f.toAlgebra
  have hge : 1 ≤ Module.rank k L :=
    Module.one_le_rank_iff.mpr ⟨Algebra.linearMap k L,f.injective⟩
  have he : Module.rank k L = 1 := le_antisymm h hge
  exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
    (Module.rank_eq_one_iff_finrank_eq_one.mp he)).2

end ResidueCounter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354588.main) := by
  with_unfolding_all
    let g := OMA.S_mo_354588.onFrac ResidueCounter.inc Subtype.val_injective
    have hcomm : g.comp (algebraMap ResidueCounter.A (FractionRing ResidueCounter.A)) =
        (algebraMap ResidueCounter.B (FractionRing ResidueCounter.B)).comp ResidueCounter.inc := by
      ext a
      simp only [g, OMA.S_mo_354588.onFrac, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
    letI : IsIntegrallyClosed ResidueCounter.A := ResidueCounter.normal_from_embedding g hcomm
    intro h
    have hle := h ResidueCounter.A ResidueCounter.B ResidueCounter.inc Subtype.val_injective
    have hgb : Function.Bijective g := ⟨g.injective,ResidueCounter.extension_surjective g hcomm⟩
    have he : ResidueCounter.degree g = 1 := ResidueCounter.degree_one_of_bijective g hgb
    have hle' : ResidueCounter.degree (IsLocalRing.ResidueField.map ResidueCounter.inc) ≤
        ResidueCounter.degree g := hle
    rw [he] at hle'
    exact ResidueCounter.residue_not_surjective (ResidueCounter.surjective_of_degree_le_one _ hle')
