import OMAStatements.S_mo_485676

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open OMA.S_mo_485676
open scoped TensorProduct

namespace OMA.P_mo_485676

noncomputable section

universe u v

section Coordinates

variable {k : Type u} [Field k]

abbrev Line (k : Type u) [Field k] := Polynomial k
abbrev Torus (k : Type u) [Field k] := Localization.Away (X : Polynomial k)

def artinSchreier (k : Type u) [Field k] (p : ℕ) : Polynomial (Line k) :=
  X ^ p - X - C X

def torusRelation (k : Type u) [Field k] (n : ℕ) : Polynomial (Line k) :=
  X ^ (n + 1) - C X * X + 1

private theorem monic_add_short {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} {g : R[X]} (h : g.natDegree < n) :
    (X ^ n + g).Monic ∧ (X ^ n + g).natDegree = n := by
  have hn : (X ^ n + g).natDegree = n :=
    (natDegree_add_eq_left_of_natDegree_lt (by simpa using h)).trans (natDegree_X_pow n)
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one n hn.le ?_, hn⟩
  simp [coeff_eq_zero_of_natDegree_lt h]

theorem artinSchreier_monic (p : ℕ) (hp : 1 < p) :
    (artinSchreier k p).Monic ∧ (artinSchreier k p).natDegree = p := by
  have hd : (-X - C (X : k[X]) : Polynomial (Line k)).natDegree ≤ 1 :=
    (natDegree_sub_le ..).trans (by simp)
  have h := monic_add_short (lt_of_le_of_lt hd hp)
  rwa [show artinSchreier k p = X ^ p + (-X - C X) by unfold artinSchreier; ring]

theorem torusRelation_monic (n : ℕ) (hn : 0 < n) :
    (torusRelation k n).Monic ∧ (torusRelation k n).natDegree = n + 1 := by
  have hd : (-C (X : k[X]) * X + 1 : Polynomial (Line k)).natDegree ≤ 1 :=
    (natDegree_add_le ..).trans (by simp [natDegree_neg])
  have h := monic_add_short (n := n + 1) (lt_of_le_of_lt hd (by omega))
  have he : torusRelation k n = X ^ (n + 1) + (-C (X : Line k) * X + 1) := by
    unfold torusRelation
    ring
  rwa [he]

theorem etale_of_adjoinRoot {R : Type*} [CommRing R] (f : R[X]) (hf : f.Monic)
    (h : IsUnit (AdjoinRoot.mk f f.derivative)) : Algebra.Etale R (AdjoinRoot f) := by
  let P : StandardEtalePair R := ⟨f, hf, f.derivative, 1, 0, 1, by simp⟩
  let unitEquiv : AdjoinRoot f ≃ₐ[AdjoinRoot f] Localization.Away (AdjoinRoot.mk f f.derivative) :=
    IsLocalization.atUnit (AdjoinRoot f) _ _ h
  have e : P.Ring ≃ₐ[R] AdjoinRoot f :=
    P.equivAwayAdjoinRoot.trans (unitEquiv.symm.restrictScalars R)
  exact Algebra.Etale.of_equiv e

def artinSchreierBase (p : ℕ) : Line k →ₐ[k] Line k :=
  aeval (X ^ p - X : Line k)

theorem artinSchreier_eval (p : ℕ) :
    (artinSchreier k p).eval₂ (artinSchreierBase p).toRingHom X = 0 := by
  simp [artinSchreier, artinSchreierBase]

def artinSchreierToLine (p : ℕ) : AdjoinRoot (artinSchreier k p) →ₐ[k] Line k :=
  AdjoinRoot.liftAlgHom _ (artinSchreierBase p) _ (artinSchreier_eval p)

def lineToArtinSchreier (p : ℕ) : Line k →ₐ[k] AdjoinRoot (artinSchreier k p) :=
  aeval (AdjoinRoot.root (artinSchreier k p))

theorem artinSchreier_root (p : ℕ) :
    AdjoinRoot.root (artinSchreier k p) ^ p - AdjoinRoot.root (artinSchreier k p) =
      AdjoinRoot.of (artinSchreier k p) X := by
  have h := AdjoinRoot.eval₂_root (artinSchreier k p)
  change Polynomial.eval₂ (AdjoinRoot.of (artinSchreier k p))
    (AdjoinRoot.root (artinSchreier k p)) (X ^ p - X - C X) = 0 at h
  simpa only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] using h

def artinSchreierEquiv (p : ℕ) : AdjoinRoot (artinSchreier k p) ≃ₐ[k] Line k := by
  refine AlgEquiv.ofAlgHom (artinSchreierToLine p) (lineToArtinSchreier p) ?_ ?_
  · apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, show lineToArtinSchreier p X = AdjoinRoot.root (artinSchreier k p) from
      aeval_X _]
    change artinSchreierToLine p (AdjoinRoot.root (artinSchreier k p)) = X
    exact AdjoinRoot.liftAlgHom_root ..
  · apply AdjoinRoot.algHom_ext'
    · apply Polynomial.algHom_ext
      simp [artinSchreierToLine, lineToArtinSchreier, artinSchreierBase, artinSchreier_root]
    · change lineToArtinSchreier p (artinSchreierToLine p (AdjoinRoot.root (artinSchreier k p))) = _
      rw [show artinSchreierToLine p (AdjoinRoot.root (artinSchreier k p)) = X from
        AdjoinRoot.liftAlgHom_root ..]
      exact aeval_X _

/-- The canonical base coordinate is sent to the Artin–Schreier polynomial. -/
theorem artinSchreierEquiv_over (p : ℕ) (t : Line k) :
    artinSchreierEquiv p (AdjoinRoot.of (artinSchreier k p) t) = artinSchreierBase p t :=
  AdjoinRoot.liftAlgHom_of (p := artinSchreier k p) (artinSchreierBase p) X
    (artinSchreier_eval (k := k) p) t

theorem artinSchreier_etale (p : ℕ) [CharP k p] (hp : 1 < p) :
    Algebra.Etale (Line k) (AdjoinRoot (artinSchreier k p)) := by
  apply etale_of_adjoinRoot _ (artinSchreier_monic p hp).1
  have he : (artinSchreier k p).derivative = -1 := by
    simp [artinSchreier, derivative_sub, derivative_X_pow]
  rw [he, map_neg, map_one]
  exact isUnit_one.neg

def torusVariable : Torus k := algebraMap (Line k) (Torus k) X

def torusInverse : Torus k := IsLocalization.Away.invSelf (X : Line k)

theorem torusVariable_mul_inverse : torusVariable * torusInverse = (1 : Torus k) :=
  IsLocalization.Away.mul_invSelf (X : Line k)

def torusBase (n : ℕ) : Line k →ₐ[k] Torus k :=
  aeval (torusVariable ^ n + torusInverse)

theorem torusRelation_eval (n : ℕ) :
    (torusRelation k n).eval₂ (torusBase n).toRingHom torusVariable = 0 := by
  simp [torusRelation, torusBase, pow_succ, add_mul, mul_comm torusInverse torusVariable,
    torusVariable_mul_inverse]

def relationToTorus (n : ℕ) : AdjoinRoot (torusRelation k n) →ₐ[k] Torus k :=
  AdjoinRoot.liftAlgHom _ (torusBase n) _ (torusRelation_eval n)

def torusRoot (n : ℕ) : AdjoinRoot (torusRelation k n) :=
  AdjoinRoot.root (torusRelation k n)

def torusRootInverse (n : ℕ) : AdjoinRoot (torusRelation k n) :=
  AdjoinRoot.of (torusRelation k n) X - torusRoot n ^ n

theorem torusRoot_mul_inverse (n : ℕ) : torusRoot n * torusRootInverse n = (1 : AdjoinRoot (torusRelation k n)) := by
  have h := AdjoinRoot.eval₂_root (torusRelation k n)
  change Polynomial.eval₂ (AdjoinRoot.of (torusRelation k n))
    (torusRoot n) (X ^ (n + 1) - C X * X + 1) = 0 at h
  simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, eval₂_X, eval₂_one] at h
  rw [torusRootInverse, mul_sub, mul_comm (torusRoot n) (AdjoinRoot.of _ X), ← pow_succ']
  linear_combination -h

def torusToRelation (n : ℕ) : Torus k →ₐ[k] AdjoinRoot (torusRelation k n) :=
  IsLocalization.Away.liftAlgHom (X : Line k) (f := aeval (torusRoot n))
    (by simpa using IsUnit.of_mul_eq_one _ (torusRoot_mul_inverse n))

theorem torusToRelation_variable (n : ℕ) :
    torusToRelation n (torusVariable : Torus k) = torusRoot n := by
  simp [torusToRelation, torusVariable, IsLocalization.Away.liftAlgHom_apply]

theorem torusToRelation_inverse (n : ℕ) :
    torusToRelation n (torusInverse : Torus k) = torusRootInverse n := by
  have h : torusRoot n * (torusToRelation n (torusInverse : Torus k)) = 1 := by
    rw [← torusToRelation_variable n, ← map_mul, torusVariable_mul_inverse, map_one]
  calc
    torusToRelation n (torusInverse : Torus k) =
        (torusRoot n * torusRootInverse n) * torusToRelation n torusInverse := by
      rw [torusRoot_mul_inverse, one_mul]
    _ = torusRootInverse n * (torusRoot n * torusToRelation n torusInverse) := by ring
    _ = torusRootInverse n := by rw [h, mul_one]

def torusEquiv (n : ℕ) : AdjoinRoot (torusRelation k n) ≃ₐ[k] Torus k := by
  refine AlgEquiv.ofAlgHom (relationToTorus n) (torusToRelation n) ?_ ?_
  · apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (X : Line k))
    apply Polynomial.ringHom_ext
    · intro c
      change ((relationToTorus n).comp (torusToRelation n)) (algebraMap (Line k) (Torus k) (C c)) =
        algebraMap (Line k) (Torus k) (C c)
      change ((relationToTorus n).comp (torusToRelation n))
          (algebraMap (Line k) (Torus k) (algebraMap k (Line k) c)) =
        algebraMap (Line k) (Torus k) (algebraMap k (Line k) c)
      rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes]
    · change relationToTorus n (torusToRelation n torusVariable) = torusVariable
      rw [torusToRelation_variable]
      exact AdjoinRoot.liftAlgHom_root ..
  · apply AdjoinRoot.algHom_ext'
    · apply Polynomial.algHom_ext
      simp [relationToTorus, torusBase, torusToRelation_variable, torusToRelation_inverse,
        torusRootInverse]
    · change torusToRelation n (relationToTorus n (torusRoot n)) = torusRoot n
      rw [show relationToTorus n (torusRoot n) = torusVariable from AdjoinRoot.liftAlgHom_root ..]
      exact torusToRelation_variable _

/-- The canonical base coordinate is sent to the sum of the indicated power and the inverse. -/
theorem torusEquiv_over (n : ℕ) (t : Line k) :
    torusEquiv n (AdjoinRoot.of (torusRelation k n) t) = torusBase n t :=
  AdjoinRoot.liftAlgHom_of (p := torusRelation k n) (torusBase n) torusVariable
    (torusRelation_eval (k := k) n) t

theorem torusRelation_etale (n : ℕ) (hn : 0 < n) (hc : (n : k) = 0) :
    Algebra.Etale (Line k) (AdjoinRoot (torusRelation k n)) := by
  apply etale_of_adjoinRoot _ (torusRelation_monic n hn).1
  have hnc : (n : Line k) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (C : k →+* Line k) hc
  have hd : (torusRelation k n).derivative = X ^ n - C X := by
    simp [torusRelation, derivative_sub, hnc]
  rw [hd, map_sub, map_pow, AdjoinRoot.mk_C]
  change IsUnit (torusRoot n ^ n - AdjoinRoot.of (torusRelation k n) X)
  have hu : IsUnit (torusRootInverse (k := k) n) :=
    IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact torusRoot_mul_inverse n)
  simpa [torusRootInverse, neg_sub] using hu.neg

end Coordinates

theorem affineVariety {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    [IsReduced R] [Algebra.FiniteType k R] : Variety (affineStructure k R) := by
  refine ⟨inferInstance, inferInstance, ?_, inferInstance⟩
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem affineTower {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S] :
    affineMap (algebraMap R S) ≫ affineMap (algebraMap k R) = affineMap (algebraMap k S) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

theorem affineTrivializesOfEtale {k R S : Type u} [Field k] [CommRing R] [Nontrivial R]
    [CommRing S] [Algebra k R] [Algebra R S] [Algebra.Etale R S] [Module.Finite R S]
    [Module.Free R S] (n : ℕ) (hn : Module.finrank R S = n) :
    EtaleLocalProduct (affineStructure k R) (affineMap (algebraMap R S))
      (affineStructure k (Fin n → k)) := by
  have hr : Module.rankAtStalk (R := R) S = n := by
    rw [Module.rankAtStalk_eq_finrank_of_free, hn]
  obtain ⟨T, hT, hAlg, hFaithful, hFinite, hEtale, hSplit⟩ :=
    Algebra.IsFiniteSplit.exists_tensorProduct_of_etale hr
  let := hT
  let := hAlg
  let := hFaithful
  let := hEtale
  have : Nontrivial T := (FaithfulSMul.algebraMap_injective R T).nontrivial
  obtain ⟨m, ⟨e⟩⟩ := hSplit.nonempty_algEquiv_fun
  have hnm : n = m := by
    calc
      n = Module.finrank R S := hn.symm
      _ = Module.finrank T (T ⊗[R] S) := Module.finrank_baseChange.symm
      _ = Module.finrank T (Fin m → T) := e.toLinearEquiv.finrank_eq
      _ = m := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  subst m
  let g := affineMap (algebraMap R T)
  have hgE : Etale g :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have hgS : Surjective g :=
    ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R T))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)).2
  let : Algebra k T := ((algebraMap R T).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq' rfl
  have hBase : g ≫ affineStructure k R = affineStructure k T := affineTower
  refine ⟨Affine T, g, hgE, hgS, ?_⟩
  let equiv : (T ⊗[R] S) ≃ₐ[T] (T ⊗[k] (Fin n → k)) :=
    e.trans (Algebra.TensorProduct.piScalarRight k T T (Fin n)).symm
  let coord : Affine (T ⊗[k] (Fin n → k)) ≅ Affine (T ⊗[R] S) :=
    Scheme.Spec.mapIso equiv.toRingEquiv.toCommRingCatIso.op
  have hCoord : coord.hom ≫ affineMap (algebraMap T (T ⊗[R] S)) =
      affineMap (algebraMap T (T ⊗[k] (Fin n → k))) := by
    change affineMap equiv.toRingHom ≫ affineMap (algebraMap T (T ⊗[R] S)) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
      (RingHom.ext equiv.commutes)
  refine ⟨pullback.congrHom hBase rfl ≪≫ pullbackSpecIso k T (Fin n → k) ≪≫ coord ≪≫
    (pullbackSpecIso R T S).symm, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  dsimp only [g]
  rw [pullbackSpecIso_inv_fst', hCoord,
    pullbackSpecIso_hom_fst']
  rw [pullback.congrHom_hom]
  erw [pullback.lift_fst, Category.comp_id]

theorem monicTrivializes {k R : Type u} [Field k] [CommRing R] [Nontrivial R] [Algebra k R] (f : Polynomial R)
    (hf : f.Monic) (het : Algebra.Etale R (AdjoinRoot f)) :
    EtaleLocalProduct (affineStructure k R) (affineMap (algebraMap R (AdjoinRoot f)))
      (affineStructure k (Fin f.natDegree → k)) := by
  let := het
  let := Module.Free.of_basis (AdjoinRoot.powerBasisAux' hf)
  let := Module.Finite.of_basis (AdjoinRoot.powerBasisAux' hf)
  apply affineTrivializesOfEtale
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux' hf), Fintype.card_fin]

variable {k : Type u} [Field k] {A : Type v} [Ring A]

theorem varietyOfIso {X Y : Scheme.{u}} (x : X ⟶ Affine k) (e : Y ≅ X) (h : Variety x) :
    Variety (e.hom ≫ x) := by
  let := h.1
  let := h.2.1
  let := h.2.2.1
  let := h.2.2.2
  exact ⟨isReduced_of_isOpenImmersion e.hom, inferInstance, inferInstance, inferInstance⟩

theorem affineOverCompat {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) :
    affineMap f.toRingHom ≫ affineStructure k R = affineStructure k S := by
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact f.commutes x

def specAlgIso {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (e : R ≃ₐ[k] S) : Affine S ≅ Affine R :=
  Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op

theorem μAlgEquiv (μ : Assignment k A) (h : MeasureLaws μ)
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (e : R ≃ₐ[k] S) :
    μ (affineStructure k R) = μ (affineStructure k S) :=
  (h.iso _ _ (specAlgIso e) (affineOverCompat e.toAlgHom)).symm

theorem rootComposite {R : Type u} [CommRing R] [Algebra k R] (f : Polynomial R) :
    affineMap (algebraMap R (AdjoinRoot f)) ≫ affineStructure k R =
      affineStructure k (AdjoinRoot f) :=
  affineOverCompat (IsScalarTower.toAlgHom k R (AdjoinRoot f))

theorem originRange :
    Set.range (affineMap (Polynomial.constantCoeff (R := k))) =
      (Set.range (affineMap (algebraMap (Line k) (Torus k))))ᶜ := by
  change Set.range (PrimeSpectrum.comap (Polynomial.constantCoeff (R := k))) =
    (Set.range (PrimeSpectrum.comap (algebraMap (Line k) (Torus k))))ᶜ
  rw [range_comap_of_surjective _ _ Polynomial.constantCoeff_surjective,
    Polynomial.ker_constantCoeff, PrimeSpectrum.localization_away_comap_range (Torus k) (X : Line k),
    PrimeSpectrum.basicOpen_eq_zeroLocus_compl, compl_compl]
  simp [PrimeSpectrum.zeroLocus_span]

set_option maxHeartbeats 500000 in
theorem lineScissor (μ : Assignment k A) (h : MeasureLaws μ) :
    μ (affineStructure k (Line k)) =
      μ (𝟙 (Affine k)) + μ (affineStructure k (Torus k)) := by
  let i := affineMap (Polynomial.constantCoeff (R := k))
  let j := affineMap (algebraMap (Line k) (Torus k))
  have hclosed : IsClosedImmersion i :=
    IsClosedImmersion.spec_of_surjective _ Polynomial.constantCoeff_surjective
  have hi : i ≫ affineStructure k (Line k) = 𝟙 (Affine k) := by
    let evalZero : Line k →ₐ[k] k := aeval 0
    have hi' : evalZero.toRingHom = Polynomial.constantCoeff := by
      exact RingHom.ext fun f => (Polynomial.coeff_zero_eq_aeval_zero f).symm
    change affineMap Polynomial.constantCoeff ≫ affineStructure k (Line k) = _
    rw [← hi', affineOverCompat]
    exact Spec.map_id _
  have hj : j ≫ affineStructure k (Line k) = affineStructure k (Torus k) :=
    affineOverCompat (IsScalarTower.toAlgHom k (Line k) (Torus k))
  have cut := h.cut (affineStructure k (Line k)) i j (affineVariety _)
    (by rw [hi]; exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩)
    (by rw [hj]; exact affineVariety (Torus k)) hclosed (by dsimp [j]; infer_instance) originRange
  simpa only [hi, hj] using cut

theorem pointLeft (μ : Assignment k A) (h : MeasureLaws μ) {Y : Scheme.{u}}
    (y : Y ⟶ Affine k) (hy : Variety y) : μ (𝟙 (Affine k)) * μ y = μ y := by
  let e : pullback (𝟙 (Affine k)) y ≅ Y := asIso (pullback.snd (𝟙 (Affine k)) y)
  have he : e.hom ≫ y = pullback.fst (𝟙 (Affine k)) y ≫ 𝟙 _ := pullback.condition.symm
  have hpoint : Variety (𝟙 (Affine k)) := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have hV : Variety (pullback.fst (𝟙 (Affine k)) y ≫ 𝟙 _) := he ▸ varietyOfIso y e hy
  have hm := h.mul (𝟙 (Affine k)) y hpoint hy hV
  exact hm.symm.trans (h.iso _ _ e he)

def productFirst (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] :
    R × S →ₐ[k] R where
  toRingHom := RingHom.fst _ _
  commutes' _ := rfl

def productSecond (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] :
    R × S →ₐ[k] S where
  toRingHom := RingHom.snd _ _
  commutes' _ := rfl

theorem affineProductCut (μ : Assignment k A) (h : MeasureLaws μ)
    (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    [IsReduced R] [IsReduced S] [Module.Finite k R] [Module.Finite k S] :
    μ (affineStructure k (R × S)) = μ (affineStructure k R) + μ (affineStructure k S) := by
  let i := affineMap (RingHom.fst R S)
  let j := affineMap (RingHom.snd R S)
  have hi : i ≫ affineStructure k (R × S) = affineStructure k R :=
    affineOverCompat (productFirst R S)
  have hj : j ≫ affineStructure k (R × S) = affineStructure k S :=
    affineOverCompat (productSecond R S)
  have hclosed : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Prod.fst_surjective
  have hopen : IsOpenImmersion j := by
    let := (RingHom.snd R S).toAlgebra
    exact IsOpenImmersion.of_isLocalization (0, 1)
  have hr : Set.range i = (Set.range j)ᶜ := by
    rw [show i = coprod.inl ≫ coprodSpec R S from (coprodSpec_inl R S).symm,
      show j = coprod.inr ≫ coprodSpec R S from (coprodSpec_inr R S).symm]
    have b : Function.Bijective (coprodSpec R S) :=
      (Scheme.Hom.homeomorph (coprodSpec R S)).bijective
    change Set.range ((coprodSpec R S) ∘ (coprod.inl : Affine R ⟶ Affine R ⨿ Affine S)) =
      (Set.range ((coprodSpec R S) ∘ (coprod.inr : Affine S ⟶ Affine R ⨿ Affine S)))ᶜ
    simp only [Set.range_comp]
    rw [(isCompl_range_inl_inr (Affine R) (Affine S)).eq_compl,
      Set.image_compl_eq b]
  have hc := h.cut (affineStructure k (R × S)) i j (affineVariety _)
    (by rw [hi]; exact affineVariety _) (by rw [hj]; exact affineVariety _) hclosed hopen hr
  rwa [hi, hj] at hc

def succPointsEquiv (n : ℕ) : (Fin (n + 1) → k) ≃ₐ[k] (k × (Fin n → k)) where
  toFun f := (f 0, fun i => f i.succ)
  invFun z := Fin.cons z.1 z.2
  left_inv f := by ext i; exact Fin.cases (by simp) (fun j => by simp) i
  right_inv := by rintro ⟨a, f⟩; simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def zeroPointsEquiv : (k × (Fin 0 → k)) ≃ₐ[k] k where
  toFun := Prod.fst
  invFun a := (a, 0)
  left_inv := by rintro ⟨a, f⟩; exact Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem splitPointsValue (μ : Assignment k A) (h : MeasureLaws μ) (n : ℕ) :
    μ (affineStructure k (Fin n → k)) = n • μ (𝟙 (Affine k)) := by
  have hId : affineStructure k k = 𝟙 (Affine k) := Spec.map_id _
  induction n with
  | zero =>
      rw [zero_nsmul]
      have hc := affineProductCut μ h k (Fin 0 → k)
      rw [μAlgEquiv μ h zeroPointsEquiv] at hc
      exact (add_left_cancel (show _ + 0 = _ + μ (affineStructure k (Fin 0 → k)) from
        (add_zero _).trans hc)).symm
  | succ n ih =>
      rw [μAlgEquiv μ h (succPointsEquiv n),
        affineProductCut μ h, hId, ih, add_nsmul, one_nsmul, add_comm]

theorem affineCoverValue (μ : Assignment k A) (h : MeasureLaws μ)
    (R : Type u) [CommRing R] [IsReduced R] [Algebra k R] [Algebra.FiniteType k R]
    (f : Polynomial (Line k)) (hf : f.Monic)
    (het : Algebra.Etale (Line k) (AdjoinRoot f)) (e : AdjoinRoot f ≃ₐ[k] R) :
    μ (affineStructure k R) = f.natDegree • μ (affineStructure k (Line k)) := by
  let : IsReduced (AdjoinRoot f) := isReduced_of_injective e e.injective
  let : Algebra.FiniteType k (AdjoinRoot f) := Algebra.FiniteType.equiv inferInstance e.symm
  let map := affineMap (algebraMap (Line k) (AdjoinRoot f))
  have hComp : map ≫ affineStructure k (Line k) = affineStructure k (AdjoinRoot f) :=
    rootComposite f
  have hVariety : Variety (map ≫ affineStructure k (Line k)) := by
    rw [hComp]
    exact affineVariety _
  have hd := h.etaleMul (affineStructure k (Line k)) map
    (affineStructure k (Fin f.natDegree → k)) (affineVariety _) hVariety (affineVariety _)
    (monicTrivializes f hf het)
  rwa [hComp, μAlgEquiv μ h e, splitPointsValue μ h, smul_mul_assoc, pointLeft μ h _ (affineVariety _)] at hd

theorem allZero (p : ℕ) (hp : p.Prime) [CharP k p] (μ : Assignment k A) (h : MeasureLaws μ) :
    ∀ ⦃Y : Scheme.{u}⦄ (y : Y ⟶ Affine k), Variety y → μ y = 0 := by
  let u₀ := μ (affineStructure k (Line k))
  let w := μ (affineStructure k (Torus k))
  have hAS := affineCoverValue μ h (Line k) (artinSchreier k p)
    (artinSchreier_monic p hp.one_lt).1 (artinSchreier_etale p hp.one_lt) (artinSchreierEquiv p)
  have hu : u₀ = p • u₀ := (artinSchreier_monic (k := k) p hp.one_lt).2 ▸ hAS
  have ht (n : ℕ) (hn : 0 < n) (hc : (n : k) = 0) : w = (n + 1) • u₀ := by
    have hT := affineCoverValue μ h (Torus k) (torusRelation k n)
      (torusRelation_monic n hn).1 (torusRelation_etale n hn hc) (torusEquiv n)
    rw [(torusRelation_monic (k := k) n hn).2] at hT
    exact hT
  have hp0 : (p : k) = 0 := CharP.cast_eq_zero k p
  have h1 := ht p hp.pos hp0
  have h2 := ht (p + p) (Nat.add_pos_left hp.pos _) (by rw [Nat.cast_add, hp0, add_zero])
  have hzero : p • u₀ = 0 := by
    rw [add_nsmul] at h1
    rw [add_nsmul, add_nsmul] at h2
    rw [h1] at h2
    have hcancel := add_right_cancel h2
    exact (add_left_cancel (show p • u₀ + 0 = p • u₀ + p • u₀ by simpa using hcancel)).symm
  have huz : u₀ = 0 := hu.trans hzero
  have hwz : w = 0 := by rw [h1, huz, nsmul_zero]
  have he : μ (𝟙 (Affine k)) = 0 := by
    have hCut := lineScissor μ h
    change u₀ = μ (𝟙 (Affine k)) + w at hCut
    simpa [huz, hwz] using hCut.symm
  intro Y y hy
  let e : pullback y (𝟙 (Affine k)) ≅ Y := asIso (pullback.fst y (𝟙 (Affine k)))
  have hm := h.mul y (𝟙 (Affine k)) hy
    (show Variety (𝟙 (Affine k)) from ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩)
    (varietyOfIso y e hy)
  change μ (e.hom ≫ y) = _ at hm
  rw [h.iso _ _ e rfl, he, mul_zero] at hm
  exact hm

end

end OMA.P_mo_485676

theorem OMA.solution : type_of% @OMA.S_mo_485676.main := by
  intro k _ A _ p hp _ μ h
  exact OMA.P_mo_485676.allZero p hp μ h
