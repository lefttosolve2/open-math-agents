import OMAStatements.S_mo_207392

open AlgebraicGeometry CategoryTheory OMA.S_mo_207392 IsLocalRing Opposite
open scoped DirectSum BigOperators

universe u

noncomputable instance oma_graded {k : Type*} [CommRing k] {ι : Type*} :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule ι k) := MvPolynomial.gradedAlgebra

lemma oma_degZero (k : Type*) [CommRing k] (ι : Type*) : Function.Bijective
    (algebraMap k (MvPolynomial.homogeneousSubmodule ι k 0)) := by
  constructor
  · intro a b h
    exact MvPolynomial.C_injective ι k (congrArg Subtype.val h)
  · intro x
    refine ⟨MvPolynomial.constantCoeff x.val, Subtype.ext ?_⟩
    exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      (Nat.eq_zero_of_le_zero ((MvPolynomial.mem_homogeneousSubmodule _ _).mp x.property).totalDegree_le)).symm

lemma oma_proper {k : Type*} [Field k] {X : Scheme} {a : X ⟶ Spec (CommRingCat.of k)}
    (h : IsProjectiveCurveOver a) : IsProper a := by
  obtain ⟨_, n, i, hi, he⟩ := h
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  have : IsScalarTower k (A 0) (MvPolynomial (Fin (n + 1)) k) :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := A 0) (A := MvPolynomial (Fin (n + 1)) k) fun _ => rfl
  have : Algebra.FiniteType (A 0) (MvPolynomial (Fin (n + 1)) k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  have : IsIso (CommRingCat.ofHom (algebraMap k (A 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (oma_degZero k _)
  rw [← he]
  change IsProper (i ≫ Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A 0))))
  infer_instance

lemma oma_close {X : Scheme} [AlgebraicGeometry.IsIntegral X] (hd : topologicalKrullDim X = 1)
    (x : X) (hx : x ≠ genericPoint X) : IsClosed ({x} : Set X) := by
  let := specializationOrder X
  let e := irreducibleSetEquivPoints (α := X)
  have dim : Order.krullDim X = 1 := (Order.krullDim_eq_of_orderIso e.symm).trans hd
  have hg : ∀ y : X, y ≤ genericPoint X := fun y => genericPoint_specializes y
  rw [← closure_eq_iff_isClosed]
  apply Set.Subset.antisymm _ subset_closure
  intro y hy
  have hl : y ≤ x := specializes_iff_mem_closure.mpr hy
  by_contra hy'
  have hlt : y < x := lt_of_le_of_ne hl (by simpa using hy')
  have hxt : x < genericPoint X := lt_of_le_of_ne (hg x) hx
  exact ((Order.krullDim_le_one_iff.mp dim.le) x).elim (fun h => hlt.not_ge (h hl)) (fun h => hxt.not_ge (h hxt.le))

lemma oma_stalk_eq {X Y : Scheme} (f : X ⟶ Y) (p : X) (q : Y) (hq : f p = q) :
    Spec.map (eqToHom (congrArg (fun y : Y => Y.presheaf.stalk y) hq.symm) ≫ f.stalkMap p) ≫
      Y.fromSpecStalk q = X.fromSpecStalk p ≫ f := by
  subst q
  simp

set_option maxHeartbeats 1000000 in
lemma oma_lift {X Y : Scheme} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Y) [IsProper f] (hf : Surjective f) (q : Y)
    (hd : topologicalKrullDim X = 1)
    (R : Subring (↥X.functionField)) [IsDiscreteValuationRing R]
    (hr : targetStalkImage f hf q ≤ R)
    (hfr : letI : Algebra R (↥X.functionField) := R.subtype.toAlgebra; IsFractionRing R (↥X.functionField))
    (hv : ∀ x : X, f x = q → x ≠ genericPoint X → ValuationRing (X.presheaf.stalk x)) :
    IsFibreStalkImage f q R := by
  let : Algebra R (↥X.functionField) := R.subtype.toAlgebra
  let p₀ := Classical.choose (hf.surj q)
  have hp₀ : f p₀ = q := Classical.choose_spec (hf.surj q)
  let j : Y.presheaf.stalk q ⟶ X.presheaf.stalk p₀ :=
    eqToHom (congrArg (fun y : Y => Y.presheaf.stalk y) hp₀.symm) ≫ f.stalkMap p₀
  let δ : X.presheaf.stalk p₀ ⟶ X.functionField := X.presheaf.stalkSpecializes (genericPoint_specializes p₀)
  let β : Y.presheaf.stalk q ⟶ CommRingCat.of R := CommRingCat.ofHom
    ((j ≫ δ).hom.codRestrict R (fun x => hr ⟨x, rfl⟩))
  let S : ValuativeCommSq f := {
    R := R, K := ↥X.functionField
    i₁ := X.fromSpecStalk (genericPoint X)
    i₂ := Spec.map β ≫ Y.fromSpecStalk q
    commSq := ⟨by
      rw [← Spec.map_comp_assoc]
      change _ = Spec.map (j ≫ δ) ≫ _
      rw [Spec.map_comp, Category.assoc, oma_stalk_eq f p₀ q hp₀]
      exact (Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc (genericPoint_specializes p₀) f).symm⟩ }
  have h_ex : ValuativeCriterion.Existence f := by
    have huc : UniversallyClosed f := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at huc
    exact huc.1
  obtain ⟨l, hl₁, hl₂⟩ := (h_ex S).exists_lift
  change Spec.map (CommRingCat.ofHom R.subtype) ≫ l = X.fromSpecStalk (genericPoint X) at hl₁
  change l ≫ f = Spec.map β ≫ Y.fromSpecStalk q at hl₂
  let p := l (closedPoint R)
  let F : X.presheaf.stalk p ⟶ CommRingCat.of R := Scheme.stalkClosedPointTo l
  let D : X.presheaf.stalk p ⟶ X.functionField := X.presheaf.stalkSpecializes (genericPoint_specializes p)
  have hF : F ≫ CommRingCat.ofHom R.subtype = D := by
    apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecStalk p)]
    rw [Spec.map_comp, Category.assoc]
    change Spec.map (CommRingCat.ofHom R.subtype) ≫ (Spec.map (Scheme.stalkClosedPointTo l) ≫ X.fromSpecStalk _) = _
    rw [Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hl₁]
    exact (Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes p)).symm
  have hneq : p ≠ genericPoint X := by
    intro hg
    have hs : Function.Surjective D := by
      dsimp only [D]
      generalize p = z at hg ⊢
      subst z
      simpa using (Function.surjective_id (α := ↥X.functionField))
    have hsub : Function.Surjective R.subtype := by
      intro x
      obtain ⟨y, hy⟩ := hs x
      exact ⟨F y, (congrArg (fun g : X.presheaf.stalk p ⟶ X.functionField => g y) hF).trans hy⟩
    exact IsDiscreteValuationRing.not_isField R
      ((RingEquiv.ofBijective R.subtype ⟨Subtype.val_injective, hsub⟩).toMulEquiv.isField (Field.toIsField _))
  have hc := oma_close hd p hneq
  have hfc : IsClosed ({f p} : Set Y) := by simpa only [Set.image_singleton] using f.isClosedMap _ hc
  have hq' : f p = q := by
    have ht : f p ∈ Set.range (Y.fromSpecStalk q) := by
      refine ⟨Spec.map β (closedPoint R), ?_⟩
      exact (congrArg (fun g : Spec (CommRingCat.of R) ⟶ Y => g (closedPoint R)) hl₂).symm
    rw [Scheme.range_fromSpecStalk, Set.mem_ofPred_eq, specializes_iff_mem_closure, hfc.closure_eq] at ht
    exact (Set.mem_singleton_iff.mp ht).symm
  have := hv p hq' hneq
  have : IsLocalHom F.hom := Scheme.isLocalHom_stalkClosedPointTo l
  refine ⟨p, hq', hc, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := (bijective_rangeRestrict_comp_of_valuationRing F.hom R.subtype
      (congrArg CommRingCat.Hom.hom hF)).2 (⟨x, ⟨⟨x, hx⟩, rfl⟩⟩ : R.subtype.range)
    exact ⟨y, (congrArg (fun g : X.presheaf.stalk p ⟶ X.functionField => g y) hF).symm.trans (congrArg Subtype.val hy)⟩
  · rintro x ⟨y, rfl⟩
    change D y ∈ R
    rw [← congrArg (fun g : X.presheaf.stalk p ⟶ X.functionField => g y) hF]
    exact (F y).property

lemma oma_chart_regular (k B : Type*) [Field k] [CommRing B] [Algebra k B]
    [Algebra.IsStandardSmooth k B] (q : Ideal B) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) := by
  classical
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := (inferInstance : Algebra.IsStandardSmooth k B).out
  let := P.isStandardSmoothOfRelativeDimension rfl
  obtain ⟨f, hf⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial P.dimension k B
  let A := MvPolynomial (Fin P.dimension) k
  let : Algebra A B := f.toRingHom.toAlgebra
  have : Algebra.Etale A B := hf
  let p := q.comap (algebraMap A B)
  have : p.IsPrime := Ideal.IsPrime.comap _
  have : q.LiesOver p := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver p q
  have ha : IsRegularLocalRing (Localization.AtPrime p) := IsRegularRing.isRegularLocalRing_localization p
  have hn : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hu : Algebra.IsUnramifiedAt A q := by unfold Algebra.IsUnramifiedAt; infer_instance
  have he : Algebra.EssFiniteType A (Localization.AtPrime q) := inferInstance
  have he' : Algebra.EssFiniteType (Localization.AtPrime p) (Localization.AtPrime q) :=
    Algebra.EssFiniteType.of_comp A _ _
  have hmap : (maximalIdeal (Localization.AtPrime p)).map
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) = _ :=
    Algebra.FormallyUnramified.map_maximalIdeal
  have hle : (maximalIdeal (Localization.AtPrime q)).spanFinrank ≤
      (maximalIdeal (Localization.AtPrime p)).spanFinrank := by
    rw [← hmap]
    exact Ideal.spanFinrank_map_le_of_fg _ (IsNoetherian.noetherian _)
  have hflat : Module.Flat (Localization.AtPrime p) (Localization.AtPrime q) := inferInstance
  have hloc : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) := inferInstance
  have hl : (maximalIdeal (Localization.AtPrime q)).LiesOver (maximalIdeal (Localization.AtPrime p)) := by
    constructor
    ext x
    simp only [Ideal.under_def, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact not_congr ⟨IsUnit.of_map _ x, fun h => h.map _⟩ |>.symm
  have ht := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (maximalIdeal (Localization.AtPrime p)) (maximalIdeal (Localization.AtPrime q))
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  calc
    _ ≤ ((maximalIdeal (Localization.AtPrime p)).spanFinrank : WithBot ℕ∞) := by exact_mod_cast hle
    _ = ringKrullDim (Localization.AtPrime p) := ha.spanFinrank_maximalIdeal
    _ ≤ ringKrullDim (Localization.AtPrime q) := by
      rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim, ht]
      exact_mod_cast le_self_add

set_option maxHeartbeats 1000000 in
lemma oma_stalk_regular {k : Type*} [Field k] {X : Scheme}
    {a : X ⟶ Spec (CommRingCat.of k)} {p : X} (h : SmoothAtPoint a p) :
    IsRegularLocalRing (X.presheaf.stalk p) := by
  obtain ⟨U, hp, hsm⟩ := h
  let x : U := ⟨p, hp⟩
  let f := U.ι ≫ a
  have hf : Smooth f := hsm
  obtain ⟨W, hW, V, hV, hx, hle, hstd⟩ := Smooth.exists_isStandardSmooth f x
  have htop : W = ⊤ := by
    apply top_le_iff.mp
    intro w hw
    rw [Subsingleton.elim w (f x)]
    exact hle hx
  subst W
  let K := (Spec (CommRingCat.of k)).presheaf.obj (op ⊤)
  let B := U.toScheme.presheaf.obj (op V)
  let f' : K ⟶ B := f.appLE ⊤ V hle
  let : Field K := (((Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv).isField
    (Field.toIsField k)).toField
  let : Algebra K B := f'.hom.toAlgebra
  have : Algebra.IsStandardSmooth K B := hstd
  let q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  have : q.IsPrime := (hV.primeIdealOf ⟨x, hx⟩).isPrime
  have hreg := oma_chart_regular (↥K) (↥B) q
  let : Algebra B (U.toScheme.presheaf.stalk x) := (U.toScheme.presheaf.germ V x hx).hom.toAlgebra
  have : IsLocalization.AtPrime (U.toScheme.presheaf.stalk x) q := hV.isLocalization_stalk ⟨x, hx⟩
  have : IsRegularLocalRing (U.toScheme.presheaf.stalk x) :=
    IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q)
      (↥(U.toScheme.presheaf.stalk x))).toRingEquiv
  have himm := (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion U.ι)).2 x
  exact IsRegularLocalRing.of_ringEquiv ((asIso (U.ι.stalkMap x)).symm.commRingCatIsoToRingEquiv)

lemma oma_stalk_dvr {X : Scheme} [AlgebraicGeometry.IsIntegral X] (p : X)
    (hd : topologicalKrullDim X = 1) (hp : p ≠ genericPoint X)
    [IsRegularLocalRing (X.presheaf.stalk p)] : IsDiscreteValuationRing (X.presheaf.stalk p) := by
  let := specializationOrder X
  let e := irreducibleSetEquivPoints (α := X)
  have dim : Order.krullDim X = 1 := (Order.krullDim_eq_of_orderIso e.symm).trans hd
  have hlt : p < genericPoint X := lt_of_le_of_ne (genericPoint_specializes p) hp
  have hdim : ringKrullDim (X.presheaf.stalk p) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight]
    apply le_antisymm ((Order.coheight_le_krullDim p).trans dim.le)
    have hpos := Order.coheight_pos.mpr (fun hm => hlt.not_ge (hm hlt.le))
    exact_mod_cast (Order.one_le_iff_pos.mpr hpos)
  have heq := (IsRegularLocalRing.iff_finrank_cotangentSpace (↥(X.presheaf.stalk p))).mp inferInstance
  rw [hdim] at heq
  apply IsLocalRing.finrank_CotangentSpace_eq_one_iff.mp
  exact_mod_cast heq

section
open HomogeneousLocalization MvPolynomial

abbrev omaA (k : Type*) [CommRing k] := homogeneousSubmodule (Fin 2) k

lemma omaX {k : Type*} [CommRing k] (i : Fin 2) : (X i : MvPolynomial (Fin 2) k) ∈ omaA k 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X _ _)

set_option maxHeartbeats 1000000 in
lemma omaGen (k : Type*) [CommRing k] : Algebra.adjoin (omaA k 0)
    (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)) = ⊤ := by
  let A := omaA k
  let B := Algebra.adjoin (A 0) (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k))
  have h (x : MvPolynomial (Fin 2) k) : x ∈ B := by
    induction x using MvPolynomial.induction_on with
    | C r => exact B.algebraMap_mem (algebraMap k (A 0) r)
    | add p q hp hq => exact B.add_mem hp hq
    | mul_X p i hp => exact B.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))
  exact top_le_iff.mp (fun x _ => h x)

noncomputable instance omaAwayAlg {k : Type*} [CommRing k] (i : Fin 2) :
    Algebra k (Away (omaA k) (X i)) :=
  ((fromZeroRingHom (omaA k) _).comp (algebraMap k (omaA k 0))).toAlgebra

noncomputable def omaRatio (k : Type*) [CommRing k] (i j : Fin 2) : Away (omaA k) (X i) :=
  Away.mk _ (omaX i) 1 (X j) (by simpa using (omaX (k := k) j))

lemma omaRatio_self {k : Type*} [CommRing k] (i : Fin 2) : omaRatio k i i = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [omaRatio, Away.val_mk, HomogeneousLocalization.val_one,
    ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by push_cast; ring⟩

lemma oma_away_prod {k : Type*} [CommRing k] (i : Fin 2) (a : ℕ) (ai : Fin 2 → ℕ)
    (h : ∑ j, ai j • (1 : ℕ) = a • 1) (hm : ∏ j, (X j : MvPolynomial (Fin 2) k)^ai j ∈ omaA k (a • 1)) :
    Away.mk (omaA k) (omaX i) a _ hm = ∏ j, omaRatio k i j ^ ai j := by
  apply HomogeneousLocalization.val_injective
  have hv : (HomogeneousLocalization.val : Away (omaA k) (X i) → Localization.Away (X i))
    = algebraMap _ _ := rfl
  rw [hv, map_prod]
  simp only [map_pow, ← hv, omaRatio, Away.val_mk, Localization.mk_pow, Localization.mk_prod]
  congr 1
  apply Subtype.ext
  push_cast
  simp only [Finset.prod_pow_eq_pow_sum, pow_one]
  congr 1
  simpa only [smul_eq_mul, mul_one] using h.symm

set_option maxHeartbeats 1000000 in
noncomputable def omaChart {k : Type*} [Field k] (i j : Fin 2) (hij : i ≠ j) :
    Polynomial k ≃ₐ[k] Away (omaA k) (X i) := by
  let e : MvPolynomial (Fin 2) k →+* Polynomial k :=
    (MvPolynomial.aeval (R := k) (fun t => if t = i then 1 else Polynomial.X)).toRingHom
  have he : e (X i) * 1 = 1 := by simp [e]
  let g := Localization.awayLift e (X i) (isUnit_iff_exists_inv.mpr ⟨1, he⟩)
  let F : Polynomial k →ₐ[k] Away (omaA k) (X i) := Polynomial.aeval (omaRatio k i j)
  have calc_ratio : g (omaRatio k i j).val = Polynomial.X := by
    rw [omaRatio, Away.val_mk]
    change g (Localization.mk (X j) ⟨(X i)^1, 1, rfl⟩) = _
    rw [Localization.awayLift_mk e (X i) (X j) 1 he 1]
    simp [e, Ne.symm hij]
  have hinj : Function.Injective F := by
    apply Function.LeftInverse.injective (g := fun r => g r.val)
    intro p
    change ((g.comp (algebraMap (Away (omaA k) (X i)) _)).comp F.toRingHom) p = p
    have hcomp : (g.comp (algebraMap (Away (omaA k) (X i)) _)).comp F.toRingHom = RingHom.id _ := by
      apply Polynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [show F.toRingHom (Polynomial.C c) = algebraMap k _ c from Polynomial.aeval_C _ _]
        change g (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.C c)) = _
        simp [g, Localization.awayLift, e]
      · simpa [F] using calc_ratio
    rw [hcomp]
    rfl
  apply AlgEquiv.ofBijective F ⟨hinj, ?_⟩
  intro w
  let N : Submodule (omaA k 0) (Away (omaA k) (X i)) := {
    __ := F.range.toSubmodule.toAddSubmonoid
    smul_mem' := by
      intro c x hx
      obtain ⟨c', rfl⟩ := (oma_degZero k (Fin 2)).2 c
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hx }
  have hspan := Away.span_mk_prod_pow_eq_top (omaX (k := k) i) X (omaGen k) (fun _ => 1) omaX
  have H : Submodule.span (omaA k 0) {x : Away (omaA k) (X i) | ∃ (a : ℕ) (ai : Fin 2 → ℕ) (h : ∑ j, ai j • (1 : ℕ) = a • 1),
      Away.mk (omaA k) (omaX i) a (∏ j, (X j : MvPolynomial (Fin 2) k)^ai j) (by
        rw [← h]; exact SetLike.prod_mem_graded _ _ _ fun l _ => SetLike.pow_mem_graded _ (omaX l)) = x} ≤ N := by
    apply Submodule.span_le.mpr
    rintro z ⟨a, ai, h, rfl⟩
    change _ ∈ F.range
    rw [oma_away_prod i a ai h]
    apply Subalgebra.prod_mem
    intro l hl
    apply Subalgebra.pow_mem
    have hl' : l = i ∨ l = j := by omega
    rcases hl' with rfl | rfl
    · rw [omaRatio_self]; exact one_mem _
    · exact ⟨Polynomial.X, Polynomial.aeval_X _⟩
  have hw : w ∈ N := H ((hspan.ge) (Submodule.mem_top : w ∈ ⊤))
  exact hw

noncomputable abbrev omaLine (k : Type*) [Field k] := Proj (omaA k)
noncomputable abbrev omaπ (k : Type*) [Field k] : omaLine k ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (omaA k) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (omaA k 0)))
noncomputable abbrev omaι (k : Type*) [Field k] (i : Fin 2) :=
  Proj.awayι (omaA k) (X i) (omaX i) Nat.one_pos

noncomputable def omaCharts (k : Type*) [Field k] (i : Fin 2) : Polynomial k ≃ₐ[k] Away (omaA k) (X i) :=
  omaChart i (1-i) (by omega)

lemma oma_cover {k : Type*} [Field k] (p : omaLine k) : ∃ i : Fin 2, p ∈ Proj.basicOpen (omaA k) (X i) := by
  have h := Proj.iSup_basicOpen_eq_top' (omaA k) X (fun i => ⟨1, omaX i⟩) (omaGen k)
  exact TopologicalSpace.Opens.mem_iSup.mp (h.ge (Set.mem_univ p))

noncomputable def omaZero (k : Type*) [Field k] : omaLine k where
  asHomogeneousIdeal := ⊥
  isPrime := by change (⊥ : Ideal (MvPolynomial (Fin 2) k)).IsPrime; infer_instance
  not_irrelevant_le := by
    intro h
    have hz := h (HomogeneousIdeal.mem_irrelevant_of_mem (omaA k) Nat.one_pos (omaX 0))
    exact X_ne_zero 0 (Ideal.mem_bot.mp hz)

lemma oma_int (k : Type*) [Field k] : AlgebraicGeometry.IsIntegral (omaLine k) := by
  have hc : closure ({omaZero k} : Set (omaLine k)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact (ProjectiveSpectrum.le_iff_mem_closure (omaA k) (omaZero k) x).mp
      (show (omaZero k).asHomogeneousIdeal ≤ x.asHomogeneousIdeal from bot_le)
  have hi : IrreducibleSpace (omaLine k) := (irreducibleSpace_def _).mpr (by
    simpa only [hc, Set.top_eq_univ] using (isIrreducible_singleton (x := omaZero k)).closure)
  have hr (p : omaLine k) : _root_.IsReduced ((omaLine k).presheaf.stalk p) := by
    obtain ⟨i, hi⟩ := oma_cover p
    rw [← Proj.opensRange_awayι (omaA k) _ (omaX i) Nat.one_pos] at hi
    obtain ⟨x, rfl⟩ := hi
    have hd : IsDomain (Away (omaA k) (X i)) :=
      Function.Injective.isDomain (omaCharts k i).symm.toRingHom (omaCharts k i).symm.injective
    let f := omaι k i
    have hi := (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion f)).2 x
    let e := (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
    have hD : IsDomain ((omaLine k).presheaf.stalk (f x)) := Function.Injective.isDomain e.toRingHom e.injective
    infer_instance
  have : AlgebraicGeometry.IsReduced (omaLine k) := isReduced_of_isReduced_stalk _
  exact isIntegral_of_irreducibleSpace_of_isReduced _

lemma oma_dim (k : Type*) [Field k] : topologicalKrullDim (omaLine k) = 1 := by
  have hc (i : Fin 2) : topologicalKrullDim (Spec (CommRingCat.of (Away (omaA k) (X i)))) = 1 := by
    change topologicalKrullDim (PrimeSpectrum (Away (omaA k) (X i))) = 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ← (omaCharts k i).toRingEquiv.ringKrullDim]
    exact IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField k)
  apply le_antisymm _ ((hc 0).ge.trans (omaι k 0).isOpenEmbedding.isInducing.topologicalKrullDim_le)
  let := specializationOrder (omaLine k)
  rw [show topologicalKrullDim (omaLine k) = Order.krullDim (omaLine k) from
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := omaLine k)), Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro p
  obtain ⟨i, hi⟩ := oma_cover p
  rw [← Proj.opensRange_awayι (omaA k) _ (omaX i) Nat.one_pos] at hi
  obtain ⟨x, rfl⟩ := hi
  change (Order.coheight (omaι k i x) : WithBot ℕ∞) ≤ 1
  rw [coheight_eq_of_isOpenImmersion]
  refine (Order.coheight_le_krullDim x).trans ?_
  rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Spec (CommRingCat.of (Away (omaA k) (X i)))))]
  exact (hc i).le

set_option maxHeartbeats 1000000 in
lemma oma_smooth {k : Type*} [Field k] (p : omaLine k) : SmoothAtPoint (omaπ k) p := by
  obtain ⟨i, hi⟩ := oma_cover p
  have hs : Smooth (omaι k i ≫ omaπ k) := by
    change Smooth (Proj.awayι (omaA k) (X i) (omaX i) Nat.one_pos ≫ Proj.toSpecZero (omaA k) ≫ _)
    rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, HasRingHomProperty.Spec_iff (P := @Smooth)]
    change (algebraMap k (Away (omaA k) (X i))).Smooth
    have : Algebra.Smooth k (Polynomial k) := by constructor <;> infer_instance
    exact RingHom.smooth_algebraMap.mpr (Algebra.Smooth.of_equiv (omaCharts k i))
  refine ⟨_, hi, ?_⟩
  let e := Proj.basicOpenIsoSpec (omaA k) (X i) (omaX i) Nat.one_pos
  have hsm := smooth_comp e.hom (omaι k i ≫ omaπ k)
  simpa only [omaι, Proj.awayι, e, Iso.hom_inv_id_assoc, Category.assoc] using hsm

end

lemma oma_two {k : Type*} [CommRing k] (h2 : (2:k) = 0) (X : Scheme) (a : X ⟶ Spec (CommRingCat.of k)) (U : X.Opensᵒᵖ) :
    (2 : X.presheaf.obj U) = 0 := by
  let f := ((Scheme.ΓSpecIso _).inv ≫ a.appTop ≫ X.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op).hom
  simpa only [map_ofNat, map_zero] using congrArg f h2

def omaSq (A : Type*) [CommRing A] (h : (2 : A) = 0) : A →+* A where
  toFun x := x ^ 2
  map_one' := one_pow 2
  map_zero' := zero_pow (by decide)
  map_mul' x y := mul_pow x y 2
  map_add' x y := by rw [add_sq, h, zero_mul, zero_mul, add_zero]

noncomputable abbrev omaFrobPre {k : Type*} [CommRing k] (h2 : (2:k) = 0) (X : Scheme) (a : X ⟶ Spec (CommRingCat.of k)) :
    X.toPresheafedSpace ⟶ X.toPresheafedSpace where
  base := 𝟙 _
  c := {
    app := fun U => CommRingCat.ofHom (omaSq _ (oma_two h2 X a U))
    naturality := by
      intro U V g
      ext x
      exact (map_pow (X.presheaf.map g).hom x 2).symm }

lemma omaFrob_stalk {k : Type*} [CommRing k] (h2 : (2:k) = 0) (X : Scheme) (a : X ⟶ Spec (CommRingCat.of k))
    (x : X) (y : X.presheaf.stalk x) : (omaFrobPre h2 X a).stalkMap x y = y ^ 2 := by
  obtain ⟨U, hU, s, rfl⟩ := X.presheaf.exists_germ_eq y
  have H := PresheafedSpace.stalkMap_germ (omaFrobPre h2 X a) U x hU
  change X.presheaf.germ U x hU ≫ (omaFrobPre h2 X a).stalkMap x =
    CommRingCat.ofHom (omaSq _ (oma_two h2 X a (op U))) ≫ X.presheaf.germ U x hU at H
  exact (congrArg (fun f : X.presheaf.obj (op U) ⟶ X.presheaf.stalk x => f s) H).trans
    (map_pow (X.presheaf.germ U x hU).hom s 2)

noncomputable abbrev omaFrob {k : Type*} [CommRing k] (h2 : (2:k) = 0) (X : Scheme) (a : X ⟶ Spec (CommRingCat.of k)) : X ⟶ X where
  toHom := omaFrobPre h2 X a
  prop := by
    intro x
    constructor
    intro y hy
    exact (isUnit_pow_iff (by decide : 2 ≠ 0)).mp ((omaFrob_stalk h2 X a x y) ▸ hy)

lemma omaFrob_over (X : Scheme.{u}) (h2 : (2 : ULift.{u} (ZMod 2)) = 0)
    (a : X ⟶ Spec (CommRingCat.of (ULift.{u} (ZMod 2)))) : omaFrob h2 X a ≫ a = a := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso _).inv]
  apply CommRingCat.hom_ext
  let e := (ULift.ringEquiv : ULift.{u} (ZMod 2) ≃+* ZMod 2).symm
  let g := ((Scheme.ΓSpecIso _).inv ≫ (omaFrob h2 X a ≫ a).appTop).hom
  let g' := ((Scheme.ΓSpecIso _).inv ≫ a.appTop).hom
  change g = g'
  apply RingHom.ext
  intro x
  obtain ⟨z, rfl⟩ := e.surjective x
  exact DFunLike.congr_fun (Subsingleton.elim (g.comp e.toRingHom) (g'.comp e.toRingHom)) z

lemma omaFrob_example {k : Type*} [Field k] (h2 : (2:k) = 0) (X : Scheme) [AlgebraicGeometry.IsIntegral X]
    (a : X ⟶ Spec (CommRingCat.of k)) (q : X) [IsDiscreteValuationRing (X.presheaf.stalk q)] :
    ∃ (hf : Surjective (omaFrob h2 X a)) (R : Subring (↥X.functionField)), IsDiscreteValuationRing R ∧
      targetStalkImage (omaFrob h2 X a) hf q ≤ R ∧ ¬ IsFibreStalkImage (omaFrob h2 X a) q R := by
  let f := omaFrob h2 X a
  have hf : Surjective f := ⟨fun x => ⟨x, rfl⟩⟩
  let A := X.presheaf.stalk q
  let d := algebraMap (↥A) (↥X.functionField)
  let F : A →+* X.functionField := d.comp (f.stalkMap q).hom
  have hF (x : A) : F x = d (x^2) := congrArg d (omaFrob_stalk h2 X a q x)
  have hd : Function.Injective d := IsFractionRing.injective _ _
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    have hz : x ^ 2 = 0 := hd ((hF x).symm.trans (hx.trans (map_zero _).symm))
    exact (pow_eq_zero_iff'.mp hz).1
  let e := RingEquiv.ofBijective F.rangeRestrict ⟨fun _ _ h => hi (congrArg Subtype.val h), F.rangeRestrict_surjective⟩
  refine ⟨hf, F.range, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e, ?_, ?_⟩
  · have H (p : X) (hp : f.base p = q) :
        ((algebraMap (↥(X.presheaf.stalk p)) (↥X.functionField)).comp
          (eqToHom (congrArg (fun y : X => X.presheaf.stalk y) hp.symm) ≫ f.stalkMap p).hom).range ≤ F.range := by
      have hp' : p = q := hp
      subst p
      change (d.comp (eqToHom (show A = A from rfl) ≫ f.stalkMap q).hom).range ≤ F.range
      simp only [eqToHom_refl]
      exact le_rfl
    exact H _ (Classical.choose_spec (hf.surj q))
  · rintro ⟨p, hp, _, h⟩
    have hp' : p = q := hp
    subst p
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
    have hm : d π ∈ F.range := h.symm ▸ (show d π ∈ d.range from ⟨π, rfl⟩)
    obtain ⟨y, hy⟩ := hm
    have hy' : y ^ 2 = π := hd ((hF y).symm.trans hy)
    obtain hu | hu := hπ.isUnit_or_isUnit (by simpa [pow_two] using hy'.symm)
    all_goals exact hπ.not_isUnit (hy' ▸ hu.pow 2)

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_207392.main := by
  constructor
  · let k := ULift (ZMod 2)
    let X := omaLine k
    have hX : AlgebraicGeometry.IsIntegral X := oma_int k
    let a : X ⟶ Spec (CommRingCat.of k) := omaπ k
    have h2 : (2 : k) = 0 := by
      apply ULift.ext
      exact (show (2 : ZMod 2) = 0 by decide)
    have hd : topologicalKrullDim X = 1 := oma_dim k
    let := specializationOrder X
    have dim : Order.krullDim X = 1 := (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)).symm).trans hd
    obtain ⟨q, y, hlt⟩ := Order.one_le_krullDim_iff.mp dim.ge
    have hq : q ≠ genericPoint X := fun e => hlt.not_ge (e ▸ genericPoint_specializes y)
    have hreg := oma_stalk_regular (oma_smooth q)
    have hdvr := oma_stalk_dvr q hd hq
    obtain ⟨hf, R, hR, hle, hne⟩ := omaFrob_example (k := k) h2 X a q
    have hproj : IsProjectiveCurveOver a := ⟨hd, 1, 𝟙 X, inferInstance, Category.id_comp _⟩
    refine ⟨k, inferInstance, X, X, hX, hX, a, a, omaFrob h2 X a, hf, q, R, ?_, hR, hle, hne⟩
    exact ⟨hproj, hproj, omaFrob_over X h2 a, oma_close hd q hq, oma_smooth q, fun p _ => oma_smooth p⟩
  · intro k _ C C' _ _ a b f hf q h R hdvr hle hfr
    have hpa := oma_proper h.1
    have hpb := oma_proper h.2.1
    have : IsProper (f ≫ b) := h.2.2.1.symm ▸ hpa
    have : IsProper f := IsProper.of_comp f b
    apply oma_lift f hf q h.1.1 R hle hfr
    intro x hx hn
    have := oma_stalk_regular (h.2.2.2.2.2 x hx)
    have := oma_stalk_dvr x h.1.1 hn
    infer_instance
