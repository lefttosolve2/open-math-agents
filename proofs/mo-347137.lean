import OMAStatements.S_mo_347137
import Mathlib

-- Problem: mo-347137
-- Upstream: https://mathoverflow.net/questions/347137
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_347137

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingTheory.Sequence
open OMA.S_mo_347137
open scoped Pointwise

universe u

lemma transfer {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R]
    [IsLocalRing S] (e : R ≃+* S) (h : HasFullRegularSequence R R) :
    HasFullRegularSequence S S := by
  obtain ⟨rs, hr, hreg, hl⟩ := h
  refine ⟨rs.map e, ?_, ?_, ?_⟩
  · intro r hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal e]
    exact Ideal.mem_map_of_mem e (hr a ha)
  · refine (e.toAddEquiv.isRegular_congr (as := rs) (bs := rs.map e) ?_).mp hreg
    exact List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ y => by
      change e (r * y) = e r * e y
      exact map_mul e r y)
  · simpa [← ringKrullDim_eq_of_ringEquiv e] using hl

lemma smallDomain (R : Type u) [CommRing R] [IsLocalRing R] [IsDomain R]
    (h : ringKrullDim R ≤ 1) : HasFullRegularSequence R R := by
  by_cases hzero : ringKrullDim R = 0
  · exact ⟨[], by simp, IsRegular.nil R R, by simp [hzero]⟩
  · have hpos : 0 < ringKrullDim R :=
      lt_of_le_of_ne ringKrullDim_nonneg_of_nontrivial (Ne.symm hzero)
    have hone : ringKrullDim R = 1 := by
      refine le_antisymm h ?_
      exact Order.succ_le_of_lt hpos
    have hn : IsLocalRing.maximalIdeal R ≠ ⊥ := by
      intro he
      exact hzero (ringKrullDim_eq_zero_of_isField
        ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr he))
    obtain ⟨a, ha, haz⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hn)
    have haz' : a ≠ 0 := by simpa using haz
    refine ⟨[a], by simpa using ha, ?_, by simp [hone]⟩
    apply (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
      (M := R) (by simpa using ha)).mpr
    exact (isWeaklyRegular_singleton_iff R a).mpr (IsSMulRegular.of_ne_zero haz')

lemma pidLocal {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (p : Ideal R) [p.IsPrime] : HasFullRegularSequence (Localization.AtPrime p)
      (Localization.AtPrime p) := by
  apply smallDomain
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
  exact p.height_le_ringKrullDim_of_isPrime.trans
    (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 R))

lemma polyPair {R : Type u} [CommRing R] [IsDomain R]
    (a : R) (ha : a ≠ 0) (hprime : (Ideal.span {a}).IsPrime)
    (f : Polynomial R) (hf : f ∉ Ideal.map Polynomial.C (Ideal.span {a})) :
    IsWeaklyRegular (Polynomial R) [Polynomial.C a, f] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  refine ⟨IsSMulRegular.of_ne_zero (by simpa using ha), ?_⟩
  let I : Ideal (Polynomial R) := Ideal.map Polynomial.C (Ideal.span {a})
  have he : (Polynomial.C a • (⊤ : Submodule (Polynomial R) (Polynomial R))) = I := by
    rw [← Submodule.ideal_span_singleton_smul]
    change Ideal.span {Polynomial.C a} * ⊤ = I
    simp [I, Ideal.map_span]
  let e : QuotSMulTop (Polynomial.C a) (Polynomial R) ≃ₗ[Polynomial R] ((Polynomial R) ⧸ I) :=
    Submodule.quotEquivOfEq _ _ he
  have hdomain : IsDomain ((Polynomial R) ⧸ I) :=
    Ideal.isDomain_map_C_quotient hprime
  have hnonzero : (Ideal.Quotient.mk I) f ≠ 0 :=
    fun h => hf ((Ideal.Quotient.eq_zero_iff_mem).mp h)
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro m hm
  apply e.injective
  have heq := congrArg e hm
  rw [e.map_smul, e.map_zero] at heq
  change (Ideal.Quotient.mk I) f * e m = 0 at heq
  rw [e.map_zero]
  exact (mul_eq_zero.mp heq).resolve_left hnonzero

lemma polyLocal {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (p : Ideal (Polynomial R)) [p.IsPrime] :
    HasFullRegularSequence (Localization.AtPrime p) (Localization.AtPrime p) := by
  let A := Localization.AtPrime p
  have hle : ringKrullDim (Polynomial R) ≤ 2 := by
    rw [Polynomial.ringKrullDim_of_isNoetherianRing]
    have hb : ringKrullDim R ≤ 1 :=
      Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 R)
    calc
      ringKrullDim R + 1 ≤ (1 : WithBot ℕ∞) + 1 := add_le_add_left hb 1
      _ = 2 := by norm_num
  have hdim : ringKrullDim A ≤ 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
    exact p.height_le_ringKrullDim_of_isPrime.trans hle
  by_cases htwo : ringKrullDim A = 2
  · have hpheight : p.height = 2 := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height p] at htwo
      exact WithBot.coe_injective (by simpa only [WithBot.coe_ofNat] using htwo)
    have hpd : (p.height : WithBot ℕ∞) = ringKrullDim (Polynomial R) := by
      apply le_antisymm p.height_le_ringKrullDim_of_isPrime
      simpa [hpheight] using hle
    have : FiniteRingKrullDim (Polynomial R) := finiteRingKrullDim_iff_ne_bot_and_top.mpr
      ⟨ne_bot_of_le_ne_bot (by simp : (0 : WithBot ℕ∞) ≠ ⊥) ringKrullDim_nonneg_of_nontrivial,
        ne_of_lt (lt_of_le_of_lt hle (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top (2 : ℕ))))⟩
    have hpmax : p.IsMaximal := p.isMaximal_of_height_eq_ringKrullDim hpd
    let q : Ideal R := p.comap Polynomial.C
    have hq : q.IsPrime := Ideal.comap_isPrime Polynomial.C p
    have hqht : q.height = 1 := by
      have h : p.height = q.height + 1 :=
        Polynomial.height_eq_height_add_one (p.under R) p
      rw [hpheight] at h
      have h' : q.height ≤ 1 := by
        apply (WithBot.coe_le_coe.mp (show (q.height : WithBot ℕ∞) ≤ 1 from
          q.height_le_ringKrullDim_of_isPrime.trans
            (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 R))))
      have hne : q.height ≠ 0 := by
        intro h0
        rw [h0] at h
        norm_num at h
      exact le_antisymm h' (Order.one_le_iff_ne_zero.mpr hne)
    have hqmax : q.IsMaximal := hq.isMaximal (by
      intro hqbot
      simp [hqbot] at hqht)
    obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal q
    have ha0 : a ≠ 0 := by
      intro hz
      simp [hz] at ha
      simp [ha] at hqht
    have hleqp : Ideal.map Polynomial.C q ≤ p := Ideal.map_comap_le
    have hneqp : Ideal.map Polynomial.C q ≠ p := by
      intro he
      have ht := Polynomial.height_map_C q
      rw [he, hpheight, hqht] at ht
      norm_num at ht
    obtain ⟨f, hf, hfn⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hleqp hneqp)
    have ha' : q = Ideal.span {a} := ha
    have hweak : IsWeaklyRegular (Polynomial R) [Polynomial.C a, f] :=
      polyPair a ha0 (by rw [← ha']; exact hq) f (by simpa [← ha] using hfn)
    have hmem : ∀ r ∈ [Polynomial.C a, f], r ∈ p := by
      intro r hr
      simp at hr
      rcases hr with rfl | rfl
      · change a ∈ q
        rw [ha]
        exact Ideal.subset_span (Set.mem_singleton a)
      · exact hf
    refine ⟨[Polynomial.C a, f].map (algebraMap (Polynomial R) A), ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A p s).mpr (hmem s hs)
    · exact hweak.isRegular_of_isLocalization_of_mem A p hmem
    · simpa using htwo.symm
  · apply smallDomain
    exact Order.le_of_lt_succ (lt_of_le_of_ne hdim htwo)


lemma cmProd {R S : Type u} [CommRing R] [CommRing S]
    (hR : IsCohenMacaulayScheme (Spec (.of R)))
    (hS : IsCohenMacaulayScheme (Spec (.of S))) :
    IsCohenMacaulayScheme (Spec (.of (R × S))) := by
  let f := coprodSpec R S
  intro x
  obtain ⟨z, rfl⟩ := f.homeomorph.surjective x
  obtain ⟨y | y, rfl⟩ := (coprodMk (Spec (.of R)) (Spec (.of S))).surjective z
  · apply transfer (asIso (f.stalkMap _)).commRingCatIsoToRingEquiv.symm
    rw [coprodMk_inl]
    exact transfer (asIso ((coprod.inl : Spec (.of R) ⟶ _).stalkMap y)).commRingCatIsoToRingEquiv.symm (hR y)
  · apply transfer (asIso (f.stalkMap _)).commRingCatIsoToRingEquiv.symm
    rw [coprodMk_inr]
    exact transfer (asIso ((coprod.inr : Spec (.of S) ⟶ _).stalkMap y)).commRingCatIsoToRingEquiv.symm (hS y)

lemma cmSpec {R : Type u} [CommRing R]
    (h : ∀ (p : Ideal R) [p.IsPrime],
    HasFullRegularSequence (Localization.AtPrime p) (Localization.AtPrime p)) :
    IsCohenMacaulayScheme (Spec (.of R)) := by
  intro x
  have hp : x.asIdeal.IsPrime := x.2
  exact transfer (Spec.stalkIso (.of R) x).commRingCatIsoToRingEquiv.symm (h x.asIdeal)

lemma cmOpen {X : Scheme.{u}} (h : IsCohenMacaulayScheme X) (U : X.Opens) :
    IsCohenMacaulayScheme U.toScheme := by
  intro x
  exact transfer (asIso (U.ι.stalkMap x)).commRingCatIsoToRingEquiv (h (U.ι x))

noncomputable def unitOverIso (X : Scheme.{u}) (U : X.Opens) :
    (SheafOfModules.unit X.ringCatSheaf).over U ≅
      SheafOfModules.unit (X.ringCatSheaf.over U) :=
  Iso.refl _

noncomputable def unitPresentation {C : Type u} [Category.{u} C]
    {J : GrothendieckTopology C} (R : CategoryTheory.Sheaf J RingCat.{u})
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] :
    {pres : (SheafOfModules.unit R).Presentation // pres.IsFinite} := by
  let M := SheafOfModules.unit R
  let g : SheafOfModules.free (R := R) PUnit.{u+1} ⟶ M :=
    Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan _) (fun _ => 𝟙 M)
  have hg : SheafOfModules.ιFree (R := R) PUnit.unit ≫ g = 𝟙 M := by
    exact Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan _) _ _
  let e : SheafOfModules.free (R := R) PUnit.{u+1} ≅ M :=
    { hom := g
      inv := SheafOfModules.ιFree PUnit.unit
      hom_inv_id := by
        apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan _)
        intro i
        cases i
        change SheafOfModules.ιFree PUnit.unit ≫ (g ≫ SheafOfModules.ιFree PUnit.unit) =
          SheafOfModules.ιFree PUnit.unit ≫ 𝟙 (SheafOfModules.free PUnit.{u+1})
        rw [← Category.assoc, hg]
        exact Category.id_comp _
      inv_hom_id := hg }
  have he : IsIso e.hom := e.isIso_hom
  have hep : Epi e.hom := IsIso.epi_of_iso _
  let k : SheafOfModules.free (R := R) PEmpty.{u+1} ⟶ SheafOfModules.free PUnit.{u+1} := 0
  let pres : M.Presentation :=
    SheafOfModules.presentationOfIsCokernelFree k e.hom (by simp [k]) <|
      CokernelCofork.IsColimit.ofπ' _ _ (fun l _ => ⟨e.inv ≫ l, by simp⟩)
  refine ⟨pres, ?_⟩
  exact ⟨⟨inferInstanceAs (Finite PUnit.{u+1})⟩, ⟨inferInstanceAs (Finite PEmpty.{u+1})⟩⟩

lemma unitFinite (X : Scheme.{u}) :
    SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) (SheafOfModules.unit X.ringCatSheaf) := by
  classical
  let q : SheafOfModules.QuasicoherentData (R := X.ringCatSheaf) (SheafOfModules.unit X.ringCatSheaf) :=
    { I := PUnit.{u+1}
      X := fun _ => ⊤
      coversTop := by
        intro V
        apply (Opens.grothendieckTopology X).superset_covering _
          ((Opens.grothendieckTopology X).top_mem V)
        intro W f _
        exact ⟨PUnit.unit, ⟨homOfLE le_top⟩⟩
      presentation := fun i => (unitPresentation (X.ringCatSheaf.over ⊤)).1 }
  constructor
  refine ⟨q, ?_⟩
  constructor
  intro i
  exact (unitPresentation (X.ringCatSheaf.over ⊤)).2

lemma unitFull {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    (h : HasFullRegularSequence (Localization.AtPrime p) (Localization.AtPrime p)) :
    HasFullRegularSequence (Localization.AtPrime p) (LocalizedModule.AtPrime p R) := by
  let A := Localization.AtPrime p
  let M := LocalizedModule.AtPrime p R
  let e : M ≃ₗ[A] A :=
    (IsLocalizedModule.isBaseChange p.primeCompl A (LocalizedModule.mkLinearMap p.primeCompl R)).equiv.symm
      ≪≫ₗ (IsBaseChange.linearMap R A).equiv
  obtain ⟨rs, hr, hreg, hl⟩ := h
  exact ⟨rs, hr, (e.isRegular_congr rs).mpr hreg, hl⟩

lemma unitMCM {X : Scheme.{u}} (h : IsCohenMacaulayScheme X) :
    IsMaximalCohenMacaulaySheaf (SheafOfModules.unit X.ringCatSheaf : X.Modules) := by
  refine ⟨unitFinite X, ?_⟩
  intro V hV p
  change Subsingleton (LocalizedModule.AtPrime p.asIdeal Γ(X, V)) ∨
    HasFullRegularSequence (Localization.AtPrime p.asIdeal)
      (LocalizedModule.AtPrime p.asIdeal Γ(X, V))
  right
  apply unitFull
  let x : V := ⟨hV.fromSpec p, by
    have hx : hV.fromSpec p ∈ hV.fromSpec.opensRange := ⟨p, rfl⟩
    simpa only [hV.opensRange_fromSpec] using hx⟩
  have hp : hV.primeIdealOf x = p := by
    apply hV.fromSpec.isEmbedding.injective
    exact hV.fromSpec_primeIdealOf x
  let : Algebra Γ(X, V) (X.presheaf.stalk (x : X)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf x
  have hl : IsLocalization.AtPrime (X.presheaf.stalk (x : X)) p.asIdeal := by
    rw [← hp]
    exact hV.isLocalization_stalk x
  exact transfer (IsLocalization.algEquiv p.asIdeal.primeCompl (X.presheaf.stalk (x : X))
      (Localization.AtPrime p.asIdeal)).toRingEquiv (h x)


lemma noFull {A M : Type u} [CommRing A] [IsLocalRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] [Nontrivial M]
    (hDim : ringKrullDim A = 1) (a : A) (ha : a ∈ IsLocalRing.maximalIdeal A)
    (hs : Function.Surjective (fun m : M => a • m)) :
    ¬ HasFullRegularSequence A M := by
  rintro ⟨rs, hr, hreg, hlen⟩
  rw [hDim] at hlen
  have hlen' : rs.length = 1 := by exact_mod_cast hlen
  obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp hlen'
  have hrreg := (isWeaklyRegular_singleton_iff M r).mp hreg.toIsWeaklyRegular
  have hrne : r ≠ 0 := by
    intro hrzero
    subst r
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    exact hm (hrreg (by simp : (0 : A) • m = (0 : A) • (0 : M)))
  have hA : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr (by rw [hDim]; rfl)
  have hrad : a ∈ (Ideal.span {r}).radical := by
    rw [Ideal.radical_eq_sInf]
    apply Ideal.mem_sInf.mpr
    intro I hI
    have hI' : I.IsPrime := hI.2
    have hne : I ≠ ⊥ := by
      intro hbot
      have hh : r ∈ I := hI.1 (Ideal.subset_span (Set.mem_singleton r))
      exact hrne (by simpa [hbot] using hh)
    rw [IsLocalRing.eq_maximalIdeal (hI'.isMaximal_of_ne_bot hne)]
    exact ha
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hn
  have hsPow : ∀ n : ℕ, Function.Surjective (fun m : M => a ^ n • m) := by
    intro k
    induction k with
    | zero => intro m; exact ⟨m, by simp⟩
    | succ k ih =>
      intro m
      obtain ⟨l, hl⟩ := hs m
      obtain ⟨j, hj⟩ := ih l
      exact ⟨j, by change a ^ (k+1) • j = m; rw [pow_succ', mul_smul]; exact (congrArg (a • ·) hj).trans hl⟩
  have hrSurj : Function.Surjective (fun m : M => r • m) := by
    intro m
    obtain ⟨l, hl⟩ := hsPow n m
    exact ⟨b • l, by change r • (b • l) = m; rw [← mul_smul, ← hb]; exact hl⟩
  apply hreg.top_ne_smul
  rw [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq, Submodule.ideal_span_singleton_smul]
  apply le_antisymm _ le_top
  intro m _
  obtain ⟨l, hl⟩ := hrSurj m
  exact (Submodule.mem_smul_pointwise_iff_exists m r ⊤).mpr ⟨l, Submodule.mem_top, hl⟩

lemma badLocalized {R B : Type u} [CommRing R] [CommRing B]
    (g : R →+* B) (hinj : Function.Injective g)
    (p : Ideal R) [p.IsPrime]
    (a : R) (ha : a ∈ p) (hu : IsUnit (g a))
    [IsDomain (Localization.AtPrime p)] (hdim : ringKrullDim (Localization.AtPrime p) = 1) :
    letI := g.toAlgebra
    ¬ (Subsingleton (LocalizedModule.AtPrime p B) ∨
      HasFullRegularSequence (Localization.AtPrime p) (LocalizedModule.AtPrime p B)) := by
  let := g.toAlgebra
  let A := Localization.AtPrime p
  let M := LocalizedModule.AtPrime p B
  have hn : Nontrivial M := by
    refine ⟨⟨LocalizedModule.mk 1 (1 : p.primeCompl), 0, ?_⟩⟩
    intro hz
    rw [← LocalizedModule.zero_mk (1 : p.primeCompl)] at hz
    obtain ⟨s, hs⟩ := LocalizedModule.mk_eq.mp hz
    have hzero : g (s : R) = 0 := by
      simp only [one_smul, smul_zero] at hs
      change g (s : R) * 1 = 0 at hs
      simpa using hs
    exact s.2 (by rw [show (s : R) = 0 from hinj (by simpa using hzero)]; exact p.zero_mem)
  intro h
  rcases h with h | h
  · exact (not_nontrivial_iff_subsingleton.mpr h) hn
  · apply noFull hdim (algebraMap R A a) ((IsLocalization.AtPrime.to_map_mem_maximal_iff A p a).mpr ha) _ h
    intro m
    induction m using LocalizedModule.induction_on with
    | _ b s =>
      obtain ⟨v, hv⟩ := hu
      refine ⟨LocalizedModule.mk (↑v⁻¹ * b) s, ?_⟩
      change (algebraMap R A a) • LocalizedModule.mk (↑v⁻¹ * b) s = _
      rw [algebraMap_smul, LocalizedModule.smul'_mk]
      change LocalizedModule.mk (g a * (↑v⁻¹ * b)) s = _
      rw [← hv, ← mul_assoc]
      simp


lemma pushData {X : Scheme.{u}} [IsAffine X] (a : Γ(X, ⊤))
    (ha : a ∈ nonZeroDivisors Γ(X, ⊤)) (U : X.Opens) (hU : U = X.basicOpen a) :
    Function.Injective (U.ι.app ⊤).hom ∧ IsUnit ((U.ι.app ⊤) a) := by
  subst U
  let U := X.basicOpen a
  let W := U.ι ''ᵁ U.ι ⁻¹ᵁ (⊤ : X.Opens)
  have hW : W = U := by
    exact U.ι_image_top
  let e := X.presheaf.mapIso (eqToIso hW).op
  have he : (U.ι.app (⊤ : X.Opens)) =
      X.presheaf.map (homOfLE (x := U) le_top).op ≫ e.hom := by
    rw [Scheme.Opens.ι_app]
    change X.presheaf.map _ = X.presheaf.map _ ≫ X.presheaf.map _
    rw [← X.presheaf.map_comp]
    congr 1
  have hinj : Function.Injective (algebraMap Γ(X, ⊤) Γ(X, U)) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr ha)
  have hu : IsUnit (algebraMap Γ(X, ⊤) Γ(X, U) a) :=
    IsLocalization.Away.algebraMap_isUnit a
  rw [he]
  exact ⟨e.commRingCatIsoToRingEquiv.injective.comp hinj, hu.map e.hom.hom⟩

noncomputable def locEquiv {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (p : Ideal B) [p.IsPrime] :
    Localization.AtPrime (p.comap e) ≃+* Localization.AtPrime p :=
  IsLocalization.ringEquivOfRingEquiv _ _ e (e.map_primeCompl_comap_eq p)

noncomputable def stalkEquiv {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (x : X) :
    Y.presheaf.stalk (f x) ≃+* X.presheaf.stalk x :=
  (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv

lemma counter (S : Type u) [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
    (a0 : S) (ha0 : a0 ≠ 0) (hmax : (Ideal.span {a0}).IsMaximal) :
    ¬ (type_of% @OMA.S_mo_347137.main.{u}) := by
  intro H
  let T := Polynomial S
  let R := S × T
  let X := Spec (CommRingCat.of R)
  have hcm : IsCohenMacaulayScheme X :=
    cmProd (cmSpec pidLocal) (cmSpec polyLocal)
  let f : Spec (CommRingCat.of S) ⟶ X := Spec.map (CommRingCat.ofHom (RingHom.fst S T))
  let g : Spec (CommRingCat.of T) ⟶ X := Spec.map (CommRingCat.ofHom (RingHom.snd S T))
  have hf : IsOpenImmersion f := by
    let := (RingHom.fst S T).toAlgebra
    exact IsOpenImmersion.of_isLocalization (1, 0)
  have hg : IsOpenImmersion g := by
    let := (RingHom.snd S T).toAlgebra
    exact IsOpenImmersion.of_isLocalization (0, 1)
  have hSfield : ¬ IsField S := by
    intro h
    let := h.toField
    have hs : IsUnit a0 := isUnit_iff_ne_zero.mpr ha0
    exact hmax.ne_top (Ideal.span_singleton_eq_top.mpr hs)
  have hdimT : ringKrullDim T = 2 := by
    change ringKrullDim (Polynomial S) = 2
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, IsPrincipalIdealRing.ringKrullDim_eq_one S hSfield]
    norm_num
  have hd : 2 ≤ topologicalKrullDim X := by
    rw [← hdimT, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim T]
    exact g.isEmbedding.isInducing.topologicalKrullDim_le
  let x0 : PrimeSpectrum S := ⟨Ideal.span {a0}, hmax.isPrime⟩
  let x : X := f x0
  have hx : IsClosed ({x} : Set X) := by
    apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal (x : PrimeSpectrum R)).mpr
    change (Ideal.comap (RingHom.fst S T) x0.asIdeal).IsMaximal
    exact Ideal.comap_isMaximal_of_surjective _ Prod.fst_surjective
  let U := puncturedOpen X x hx
  let v : R := (a0, 1)
  let e := (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv
  let a : Γ(X, ⊤) := e.symm v
  have hU : U = X.basicOpen a := by
    change U = (Spec (CommRingCat.of R)).basicOpen ((Scheme.ΓSpecIso _).inv v)
    rw [basicOpen_eq_of_affine]
    ext y
    change y ≠ x ↔ v ∉ (y : PrimeSpectrum R).asIdeal
    obtain ⟨z | z, hz⟩ := (PrimeSpectrum.primeSpectrumProd S T).symm.surjective (y : PrimeSpectrum R)
    · have hy : (y : PrimeSpectrum R) = PrimeSpectrum.comap (RingHom.fst S T) z := by
        rw [← hz, PrimeSpectrum.primeSpectrumProd_symm_inl]
      change (y : PrimeSpectrum R) ≠ PrimeSpectrum.comap (RingHom.fst S T) x0 ↔
        v ∉ (y : PrimeSpectrum R).asIdeal
      rw [hy]
      constructor
      · intro hne hv
        have hmem : a0 ∈ z.asIdeal := hv
        have heq : x0.asIdeal = z.asIdeal :=
          hmax.eq_of_le z.2.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
        exact hne (congrArg (PrimeSpectrum.comap (RingHom.fst S T)) (PrimeSpectrum.ext heq.symm))
      · intro hnot heq
        apply hnot
        rw [heq]
        exact Ideal.subset_span (Set.mem_singleton a0)
    · have hy : (y : PrimeSpectrum R) = PrimeSpectrum.comap (RingHom.snd S T) z := by
        rw [← hz, PrimeSpectrum.primeSpectrumProd_symm_inr]
      have hv : v ∉ (y : PrimeSpectrum R).asIdeal := by
        rw [hy]
        exact fun hz' => z.2.ne_top ((Ideal.eq_top_iff_one _).mpr hz')
      refine ⟨fun _ => hv, fun _ heq => hv ?_⟩
      rw [heq]
      exact Ideal.subset_span (Set.mem_singleton a0)
  have han : a ∈ nonZeroDivisors Γ(X, ⊤) := by
    apply mem_nonZeroDivisors_iff_left.mpr
    intro b hb
    apply e.injective
    have h := congrArg e hb
    rw [e.map_mul, e.map_zero] at h
    rw [show e a = v from e.apply_symm_apply v] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change a0 * (e b).1 = 0 at h1
    change 1 * (e b).2 = 0 at h2
    rw [e.map_zero]
    exact Prod.ext ((mul_eq_zero.mp h1).resolve_left ha0) (by simpa using h2)
  let p := PrimeSpectrum.comap e.toRingHom (x : PrimeSpectrum R)
  have hpa : a ∈ p.asIdeal := by
    change e (e.symm v) ∈ (x : PrimeSpectrum R).asIdeal
    rw [e.apply_symm_apply]
    exact Ideal.subset_span (Set.mem_singleton a0)
  have hxprime : (x : PrimeSpectrum R).asIdeal.IsPrime := (x : PrimeSpectrum R).2
  have hx0max : x0.asIdeal.IsMaximal := hmax
  let e1 : Localization.AtPrime p.asIdeal ≃+* Localization.AtPrime (x : PrimeSpectrum R).asIdeal :=
    locEquiv e (x : PrimeSpectrum R).asIdeal
  let e2 := (Spec.stalkIso (CommRingCat.of R) (x : X)).commRingCatIsoToRingEquiv.symm
  let e3 := @stalkEquiv _ _ f hf (x0 : Spec (CommRingCat.of S))
  let e4 := (Spec.stalkIso (CommRingCat.of S) x0).commRingCatIsoToRingEquiv
  let el := e1.trans (e2.trans (e3.trans e4))
  have hdom : IsDomain (Localization.AtPrime p.asIdeal) :=
    el.toMulEquiv.isDomain_iff.mpr inferInstance
  have hdim : ringKrullDim (Localization.AtPrime p.asIdeal) = 1 := by
    rw [ringKrullDim_eq_of_ringEquiv el]
    change ringKrullDim (Localization.AtPrime x0.asIdeal) = 1
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height x0.asIdeal,
      IsPrincipalIdealRing.height_eq_one_of_isMaximal x0.asIdeal hSfield]
    rfl
  let F : U.toScheme.Modules := SheafOfModules.unit U.toScheme.ringCatSheaf
  have hF : IsMaximalCohenMacaulaySheaf F := unitMCM (cmOpen hcm U)
  let hresult := H X hcm hd x hx F hF
  have hresult' := hresult.2 ⊤ (isAffineOpen_top X) p
  obtain ⟨hinj, hu⟩ := pushData a han U hU
  exact badLocalized (U.ι.app ⊤).hom hinj p.asIdeal a hpa hu hdim hresult'

lemma counterField (K : Type u) [Field K] : ¬ (type_of% @OMA.S_mo_347137.main.{u}) := by
  exact counter (Polynomial K) Polynomial.X Polynomial.X_ne_zero
    Polynomial.prime_X.isMaximal_span_singleton

end OMA.Aux_mo_347137

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347137.main) := by
  exact OMA.Aux_mo_347137.counterField (ULift ℚ)
