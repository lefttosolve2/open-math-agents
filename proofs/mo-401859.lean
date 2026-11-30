import OMAStatements.S_mo_401859
import Mathlib

namespace OMA.P_mo_401859

noncomputable section

open CategoryTheory CategoryTheory.Limits OMA.S_mo_401859

private structure ZeroCat where
  unit : Unit

private instance : SmallCategory ZeroCat where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

private instance : Preadditive ZeroCat where
  homGroup _ _ :=
    { add := fun _ _ => PUnit.unit
      zero := PUnit.unit
      neg := fun _ => PUnit.unit
      nsmul := fun _ _ => PUnit.unit
      zsmul := fun _ _ => PUnit.unit
      add_assoc := fun _ _ _ => rfl
      zero_add := fun _ => rfl
      add_zero := fun _ => rfl
      neg_add_cancel := fun _ => rfl
      add_comm := fun _ _ => rfl }

private instance : HasZeroObject ZeroCat :=
  ⟨⟨ZeroCat.mk (), { unique_to := fun _ => ⟨⟨PUnit.unit⟩, fun _ => rfl⟩,
                      unique_from := fun _ => ⟨⟨PUnit.unit⟩, fun _ => rfl⟩ }⟩⟩

private instance : HasBinaryBiproducts ZeroCat where
  has_binary_biproduct X Y :=
    HasBinaryBiproduct.mk
      { bicone :=
          { pt := ZeroCat.mk ()
            fst := PUnit.unit
            snd := PUnit.unit
            inl := PUnit.unit
            inr := PUnit.unit }
        isBilimit :=
          { isLimit := { lift := fun _ => PUnit.unit }
            isColimit := { desc := fun _ => PUnit.unit } } }

private instance : HasFiniteBiproducts ZeroCat where
  out _ :=
    { has_biproduct := fun f =>
        HasBiproduct.mk
          { bicone :=
              { pt := ZeroCat.mk ()
                π := fun _ => PUnit.unit
                ι := fun _ => PUnit.unit }
            isBilimit :=
              { isLimit := { lift := fun _ => PUnit.unit }
                isColimit := { desc := fun _ => PUnit.unit } } } }

private structure CountVect where
  rank : Option ℕ

private def Idx : CountVect → Type
  | ⟨some n⟩ => Fin n
  | ⟨none⟩ => ℕ

private abbrev Space (X : CountVect) : Type := Idx X →₀ ℚ

private instance : SmallCategory CountVect where
  Hom X Y := Space X →ₗ[ℚ] Space Y
  id _ := LinearMap.id
  comp f g := g.comp f

private instance : Preadditive CountVect where
  homGroup X Y := inferInstanceAs (AddCommGroup (Space X →ₗ[ℚ] Space Y))
  add_comp X Y Z f g h := by
    let f' : Space X →ₗ[ℚ] Space Y := f
    let g' : Space X →ₗ[ℚ] Space Y := g
    let h' : Space Y →ₗ[ℚ] Space Z := h
    exact LinearMap.ext fun x => h'.map_add (f' x) (g' x)
  comp_add _ _ _ _ _ _ := LinearMap.ext fun _ => rfl

private lemma hom_zero_eq {X Y : CountVect} :
    @OfNat.ofNat (X ⟶ Y) 0 (@Zero.toOfNat0 (X ⟶ Y) (HasZeroMorphisms.zero X Y)) =
      (0 : Space X →ₗ[ℚ] Space Y) := by
  have h : (0 : X ⟶ Y) + (0 : X ⟶ Y) = (0 : X ⟶ Y) := add_zero _
  change (0 : X ⟶ Y) + (0 : X ⟶ Y) = (0 : X ⟶ Y) at h
  have h' : (0 : X ⟶ Y) + (0 : X ⟶ Y) = (0 : X ⟶ Y) + (0 : Space X →ₗ[ℚ] Space Y) := by
    rw [h]
  exact add_left_cancel h'

private def zeroObj : CountVect := ⟨some 0⟩

private lemma space_zeroObj_subsingleton : Subsingleton (Space zeroObj) := by
  dsimp [Space, zeroObj, Idx]
  infer_instance

private lemma isZero_zeroObj : IsZero zeroObj := by
  have := space_zeroObj_subsingleton
  refine ⟨fun Y => ⟨⟨(0 : Space zeroObj →ₗ[ℚ] Space Y)⟩, fun f => LinearMap.ext fun x => ?_⟩,
          fun X => ⟨⟨(0 : Space X →ₗ[ℚ] Space zeroObj)⟩,
            fun f => LinearMap.ext fun _ => Subsingleton.elim _ _⟩⟩
  let f' : Space zeroObj →ₗ[ℚ] Space Y := f
  have hx : x = 0 := Subsingleton.elim x 0
  change f' x = (0 : Space zeroObj →ₗ[ℚ] Space Y) x
  rw [hx, map_zero, LinearMap.zero_apply]

private instance : HasZeroObject CountVect := ⟨⟨zeroObj, isZero_zeroObj⟩⟩

private def addObj : CountVect → CountVect → CountVect
  | ⟨some m⟩, ⟨some n⟩ => ⟨some (m + n)⟩
  | _, _ => ⟨none⟩

private def finSumNatEquiv (m : ℕ) : Fin m ⊕ ℕ ≃ ℕ where
  toFun
    | Sum.inl i => i.val
    | Sum.inr k => m + k
  invFun k := if h : k < m then Sum.inl ⟨k, h⟩ else Sum.inr (k - m)
  left_inv x := by
    cases x with
    | inl i => simp [i.isLt]
    | inr k =>
      have h : ¬ (m + k < m) := by omega
      simp [h]
  right_inv k := by
    by_cases h : k < m
    · simp [h]
    · simp [h]; omega

private def natSumNatEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun
    | Sum.inl k => 2 * k
    | Sum.inr k => 2 * k + 1
  invFun k := if k % 2 = 0 then Sum.inl (k / 2) else Sum.inr (k / 2)
  left_inv x := by
    cases x with
    | inl k => simp
    | inr k =>
      simp
      omega
  right_inv k := by
    by_cases h : k % 2 = 0
    · simp [h]; omega
    · simp [h]; omega

private def idxEquiv : (X Y : CountVect) → Idx X ⊕ Idx Y ≃ Idx (addObj X Y)
  | ⟨some _⟩, ⟨some _⟩ => finSumFinEquiv
  | ⟨some m⟩, ⟨none⟩ => finSumNatEquiv m
  | ⟨none⟩, ⟨some n⟩ => (Equiv.sumComm _ _).trans (finSumNatEquiv n)
  | ⟨none⟩, ⟨none⟩ => natSumNatEquiv

private def spaceBiprodEquiv (X Y : CountVect) :
    (Space X × Space Y) ≃ₗ[ℚ] Space (addObj X Y) :=
  (Finsupp.sumFinsuppLEquivProdFinsupp (R := ℚ) (M := ℚ)).symm.trans
    (Finsupp.domLCongr (idxEquiv X Y))

private def mkBinaryBicone (X Y : CountVect) : BinaryBicone X Y where
  pt := addObj X Y
  fst := (LinearMap.fst ℚ (Space X) (Space Y)).comp (spaceBiprodEquiv X Y).symm.toLinearMap
  snd := (LinearMap.snd ℚ (Space X) (Space Y)).comp (spaceBiprodEquiv X Y).symm.toLinearMap
  inl := (spaceBiprodEquiv X Y).toLinearMap.comp (LinearMap.inl ℚ (Space X) (Space Y))
  inr := (spaceBiprodEquiv X Y).toLinearMap.comp (LinearMap.inr ℚ (Space X) (Space Y))
  inl_fst := LinearMap.ext fun x => by
    change ((spaceBiprodEquiv X Y).symm (spaceBiprodEquiv X Y (x, 0))).1 = x
    simp
  inl_snd := by
    rw [hom_zero_eq]
    exact LinearMap.ext fun x => by
      change ((spaceBiprodEquiv X Y).symm (spaceBiprodEquiv X Y (x, 0))).2 = 0
      simp
  inr_fst := by
    rw [hom_zero_eq]
    exact LinearMap.ext fun y => by
      change ((spaceBiprodEquiv X Y).symm (spaceBiprodEquiv X Y (0, y))).1 = 0
      simp
  inr_snd := LinearMap.ext fun y => by
    change ((spaceBiprodEquiv X Y).symm (spaceBiprodEquiv X Y (0, y))).2 = y
    simp

private def mkIsBilimit (X Y : CountVect) :
    (mkBinaryBicone X Y).IsBilimit where
  isLimit :=
    { lift := fun s =>
        (spaceBiprodEquiv X Y).toLinearMap.comp
          (LinearMap.prod (s.π.app ⟨WalkingPair.left⟩) (s.π.app ⟨WalkingPair.right⟩))
      fac := fun s j => by
        let pL : Space s.pt →ₗ[ℚ] Space X := s.π.app ⟨WalkingPair.left⟩
        let pR : Space s.pt →ₗ[ℚ] Space Y := s.π.app ⟨WalkingPair.right⟩
        rcases j with ⟨j⟩
        cases j
        · exact LinearMap.ext fun x => by
            change ((spaceBiprodEquiv X Y).symm (spaceBiprodEquiv X Y (pL x, pR x))).1 = pL x
            simp
        · exact LinearMap.ext fun x => by
            change ((spaceBiprodEquiv X Y).symm (spaceBiprodEquiv X Y (pL x, pR x))).2 = pR x
            simp
      uniq := fun s m hm => by
        let pL : Space s.pt →ₗ[ℚ] Space X := s.π.app ⟨WalkingPair.left⟩
        let pR : Space s.pt →ₗ[ℚ] Space Y := s.π.app ⟨WalkingPair.right⟩
        let mf : Space s.pt →ₗ[ℚ] Space (addObj X Y) := m
        refine LinearMap.ext fun x => ?_
        apply (spaceBiprodEquiv X Y).symm.injective
        change ((spaceBiprodEquiv X Y).symm (mf x)) =
          (spaceBiprodEquiv X Y).symm (spaceBiprodEquiv X Y (pL x, pR x))
        rw [LinearEquiv.symm_apply_apply]
        apply Prod.ext
        · have h1 := LinearMap.congr_fun (hm ⟨WalkingPair.left⟩) x
          exact h1
        · have h2 := LinearMap.congr_fun (hm ⟨WalkingPair.right⟩) x
          exact h2 }
  isColimit :=
    { desc := fun s =>
        (LinearMap.coprod (s.ι.app ⟨WalkingPair.left⟩) (s.ι.app ⟨WalkingPair.right⟩)).comp
          (spaceBiprodEquiv X Y).symm.toLinearMap
      fac := fun s j => by
        let iL : Space X →ₗ[ℚ] Space s.pt := s.ι.app ⟨WalkingPair.left⟩
        let iR : Space Y →ₗ[ℚ] Space s.pt := s.ι.app ⟨WalkingPair.right⟩
        rcases j with ⟨j⟩
        cases j
        · exact LinearMap.ext fun x => by
            change (LinearMap.coprod iL iR)
              ((spaceBiprodEquiv X Y).symm (spaceBiprodEquiv X Y (x, 0))) = iL x
            simp [LinearMap.coprod_apply]
        · exact LinearMap.ext fun y => by
            change (LinearMap.coprod iL iR)
              ((spaceBiprodEquiv X Y).symm (spaceBiprodEquiv X Y (0, y))) = iR y
            simp [LinearMap.coprod_apply]
      uniq := fun s m hm => by
        let iL : Space X →ₗ[ℚ] Space s.pt := s.ι.app ⟨WalkingPair.left⟩
        let iR : Space Y →ₗ[ℚ] Space s.pt := s.ι.app ⟨WalkingPair.right⟩
        let mf : Space (addObj X Y) →ₗ[ℚ] Space s.pt := m
        refine LinearMap.ext fun z => ?_
        obtain ⟨⟨x, y⟩, rfl⟩ := (spaceBiprodEquiv X Y).surjective z
        have hxy : (x, y) = (x, (0 : Space Y)) + ((0 : Space X), y) := by
          ext <;> simp
        have h1 : mf (spaceBiprodEquiv X Y (x, 0)) = iL x :=
          LinearMap.congr_fun (hm ⟨WalkingPair.left⟩) x
        have h2 : mf (spaceBiprodEquiv X Y (0, y)) = iR y :=
          LinearMap.congr_fun (hm ⟨WalkingPair.right⟩) y
        change mf (spaceBiprodEquiv X Y (x, y)) =
          (LinearMap.coprod iL iR) ((spaceBiprodEquiv X Y).symm (spaceBiprodEquiv X Y (x, y)))
        rw [LinearEquiv.symm_apply_apply, LinearMap.coprod_apply]
        calc mf (spaceBiprodEquiv X Y (x, y))
            = mf (spaceBiprodEquiv X Y (x, 0)) + mf (spaceBiprodEquiv X Y (0, y)) := by
                rw [hxy, map_add, map_add]
          _ = iL x + iR y := congrArg₂ (· + ·) h1 h2 }

private instance : HasBinaryBiproducts CountVect where
  has_binary_biproduct X Y := HasBinaryBiproduct.mk ⟨mkBinaryBicone X Y, mkIsBilimit X Y⟩

private instance : HasFiniteBiproducts CountVect := by
  have : HasTerminal CountVect :=
    ⟨fun F => ⟨⟨{ pt := zeroObj, π := { app := fun j => j.as.elim } },
      { lift := fun _ => 0
        fac := fun _ j => j.as.elim
        uniq := fun _ _ _ =>
          LinearMap.ext fun _ => @Subsingleton.elim (Space zeroObj) space_zeroObj_subsingleton _ _ }⟩⟩⟩
  have : HasFiniteProducts CountVect := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

private def biprodIsoAddObj (X Y : CountVect) : (X ⊞ Y) ≅ addObj X Y :=
  IsLimit.conePointUniqueUpToIso (BinaryBiproduct.isLimit X Y) (mkIsBilimit X Y).isLimit

private lemma subsingleton_K0_ZeroCat : Subsingleton (K0 ZeroCat) := by
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound ?_⟩
  exact ⟨ZeroCat.mk (), ⟨{ hom := PUnit.unit, inv := PUnit.unit }⟩⟩

private lemma subsingleton_K0_CountVect : Subsingleton (K0 CountVect) := by
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound ?_⟩
  let infObj : CountVect := ⟨none⟩
  refine ⟨infObj, ⟨?_⟩⟩
  have h1 : addObj (p.1 ⊞ q.2) infObj = infObj := by
    cases (p.1 ⊞ q.2) with
    | mk r => cases r <;> rfl
  have h2 : addObj (q.1 ⊞ p.2) infObj = infObj := by
    cases (q.1 ⊞ p.2) with
    | mk r => cases r <;> rfl
  exact (biprodIsoAddObj (p.1 ⊞ q.2) infObj).trans
    ((eqToIso h1).trans ((eqToIso h2.symm).trans (biprodIsoAddObj (q.1 ⊞ p.2) infObj).symm))

private def inclFunctor : ZeroCat ⥤ CountVect where
  obj _ := zeroObj
  map _ := 0
  map_id _ := LinearMap.ext fun _ => @Subsingleton.elim (Space zeroObj) space_zeroObj_subsingleton _ _
  map_comp _ _ := LinearMap.ext fun _ => @Subsingleton.elim (Space zeroObj) space_zeroObj_subsingleton _ _

private instance : inclFunctor.Full where
  map_surjective _ :=
    ⟨PUnit.unit, LinearMap.ext fun _ => @Subsingleton.elim (Space zeroObj) space_zeroObj_subsingleton _ _⟩

private instance : inclFunctor.Faithful where
  map_injective _ := rfl

private instance : inclFunctor.Additive where
  map_add := by
    intro _ _ _ _
    exact LinearMap.ext fun _ => @Subsingleton.elim (Space zeroObj) space_zeroObj_subsingleton _ _

private def singleComplex : ChainComplex CountVect ℤ where
  X n := if n = 0 then ⟨some 1⟩ else zeroObj
  d _ _ := 0
  shape _ _ _ := rfl

private lemma singleComplex_not_homotopyEquiv (D : ChainComplex ZeroCat ℤ) :
    IsEmpty (HomotopyEquiv singleComplex ((inclFunctor.mapHomologicalComplex _).obj D)) := by
  refine ⟨fun e => ?_⟩
  have hcomm := e.homotopyHomInvId.comm 0
  have hdnext : dNext 0 e.homotopyHomInvId.hom = 0 := by
    dsimp [dNext]
    change (0 : singleComplex.X 0 ⟶ singleComplex.X _) ≫ _ = 0
    simp
  have hprev : prevD 0 e.homotopyHomInvId.hom = 0 := by
    dsimp [prevD]
    change _ ≫ (0 : singleComplex.X _ ⟶ singleComplex.X 0) = 0
    simp
  have hzero_comp : (e.hom ≫ e.inv).f 0 = 0 := by
    change e.hom.f 0 ≫ e.inv.f 0 = 0
    have hf : e.hom.f 0 = 0 :=
      LinearMap.ext fun _ => @Subsingleton.elim (Space zeroObj) space_zeroObj_subsingleton _ _
    rw [hf, zero_comp]
  rw [hdnext, hprev, hzero_comp, add_zero, zero_add] at hcomm
  rw [hom_zero_eq] at hcomm
  have hid : (0 : Space ⟨some 1⟩ →ₗ[ℚ] Space ⟨some 1⟩) = LinearMap.id := hcomm
  have h1 := LinearMap.congr_fun hid (Finsupp.single (0 : Fin 1) (1 : ℚ))
  have h01 : (0 : Fin 1 →₀ ℚ) (0 : Fin 1) = (Finsupp.single (0 : Fin 1) (1 : ℚ)) (0 : Fin 1) :=
    congrArg (fun f : Fin 1 →₀ ℚ => f (0 : Fin 1)) h1
  rw [Finsupp.zero_apply, Finsupp.single_eq_same] at h01
  norm_num at h01

end

end OMA.P_mo_401859

theorem OMA.solution : type_of% @OMA.S_mo_401859.main := by
  refine ⟨OMA.P_mo_401859.ZeroCat, OMA.P_mo_401859.CountVect,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, OMA.P_mo_401859.inclFunctor,
    inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · have := OMA.P_mo_401859.subsingleton_K0_ZeroCat
    have := OMA.P_mo_401859.subsingleton_K0_CountVect
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ?_⟩
    exact ⟨Quotient.mk (OMA.S_mo_401859.k0Setoid OMA.P_mo_401859.ZeroCat)
      (OMA.P_mo_401859.ZeroCat.mk (), OMA.P_mo_401859.ZeroCat.mk ()), Subsingleton.elim _ _⟩
  · exact ⟨OMA.P_mo_401859.singleComplex, OMA.P_mo_401859.singleComplex_not_homotopyEquiv⟩
