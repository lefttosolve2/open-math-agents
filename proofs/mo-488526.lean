import OMAStatements.S_mo_488526

open CategoryTheory OMA.S_mo_488526

namespace OMA.S_mo_488526_Proof

abbrev Vec := ModuleCat.{0} ℝ

private def dualIdeal : CategoryIdeal (Arrow Vec) where
  ideal X Y :=
    { carrier := {h : X ⟶ Y | ∃ s : X.right ⟶ Y.left, h.left = X.hom ≫ s}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {_ _} ⟨sa, ha⟩ ⟨sb, hb⟩ => ⟨sa + sb, by simp [ha, hb]⟩
      neg_mem' := fun {_} ⟨sa, ha⟩ => ⟨-sa, by simp [ha]⟩ }
  comp_mem_left := fun {_ _ _} g {f} ⟨s, hs⟩ =>
    ⟨g.right ≫ s, by
      have hcomp : (g ≫ f).left = g.left ≫ f.left := rfl
      rw [hcomp, hs, ← Category.assoc, Arrow.w g, Category.assoc]⟩
  comp_mem_right := fun {_ _ _} {f} g ⟨s, hs⟩ =>
    ⟨s ≫ g.left, by
      have hcomp : (f ≫ g).left = f.left ≫ g.left := rfl
      rw [hcomp, hs, Category.assoc]⟩

private noncomputable def kerFunctor : Arrow Vec ⥤ Vec where
  obj X := ModuleCat.of ℝ (LinearMap.ker X.hom.hom)
  map {X Y} h := ModuleCat.ofHom
    { toFun := fun x => ⟨h.left.hom x.1, by
        have hw := congrArg (fun k : X.left ⟶ Y.right => k.hom x.1) (Arrow.w h)
        change Y.hom.hom (h.left.hom x.1) = h.right.hom (X.hom.hom x.1) at hw
        rw [LinearMap.mem_ker, hw, LinearMap.mem_ker.mp x.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add h.left.hom x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul h.left.hom c x.1) }
  map_id X := by
    ext x
    rfl
  map_comp f g := by
    ext x
    rfl

private noncomputable def quotToVec : CategoryTheory.Quotient dualIdeal.toHomRel ⥤ Vec :=
  CategoryTheory.Quotient.lift dualIdeal.toHomRel kerFunctor fun {X Y} f g hfg => by
    obtain ⟨s, hs⟩ := hfg
    ext ⟨x, hx⟩
    have hdiff := congrArg (fun k : X.left ⟶ Y.left => k.hom x) hs
    change f.left.hom x - g.left.hom x = s.hom (X.hom.hom x) at hdiff
    rw [LinearMap.mem_ker.mp hx, map_zero] at hdiff
    exact Subtype.ext (sub_eq_zero.mp hdiff)

private noncomputable def vecToArrow : Vec ⥤ Arrow Vec where
  obj V := Arrow.mk (0 : V ⟶ ModuleCat.of ℝ PUnit)
  map f := Arrow.homMk f 0 (by ext x; rfl)
  map_id V := by
    apply Arrow.hom_ext
    · rfl
    · ext x; rfl
  map_comp f g := by
    apply Arrow.hom_ext
    · rfl
    · ext x; rfl

private noncomputable def vecToQuot : Vec ⥤ CategoryTheory.Quotient dualIdeal.toHomRel :=
  vecToArrow ⋙ CategoryTheory.Quotient.functor dualIdeal.toHomRel

private noncomputable def counitIso : vecToQuot ⋙ quotToVec ≅ 𝟭 Vec :=
  NatIso.ofComponents (fun V =>
    (LinearEquiv.ofBijective (LinearMap.ker (0 : V ⟶ ModuleCat.of ℝ PUnit).hom).subtype
      ⟨Subtype.val_injective, fun v => ⟨⟨v, by simp⟩, rfl⟩⟩).toModuleIso)
    (fun f => by ext x; rfl)

private lemma exists_splitting (X : Arrow Vec) :
    ∃ (π : X.left ⟶ ModuleCat.of ℝ (LinearMap.ker X.hom.hom))
      (s : X.right ⟶ X.left),
      (ModuleCat.ofHom (LinearMap.ker X.hom.hom).subtype ≫ π = 𝟙 _) ∧
      (π ≫ ModuleCat.ofHom (LinearMap.ker X.hom.hom).subtype - 𝟙 X.left = X.hom ≫ s) := by
  let K := LinearMap.ker X.hom.hom
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl K
  let pK : X.left →ₗ[ℝ] K := K.projectionOnto Q hQ
  have hpK : ∀ x : K, pK x.1 = x := fun x => Submodule.projectionOnto_apply_left hQ x
  let d : X.left →ₗ[ℝ] X.left := K.subtype.comp pK - LinearMap.id
  have hd_ker : K ≤ LinearMap.ker d := by
    intro x hx
    simp only [LinearMap.mem_ker, d, LinearMap.sub_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, LinearMap.id_apply, hpK ⟨x, hx⟩, sub_self]
  let q : (X.left ⧸ K) →ₗ[ℝ] X.left := Submodule.liftQ K d hd_ker
  let e : (X.left ⧸ K) ≃ₗ[ℝ] LinearMap.range X.hom.hom := X.hom.hom.quotKerEquivRange
  let r : LinearMap.range X.hom.hom →ₗ[ℝ] X.left := q.comp e.symm.toLinearMap
  obtain ⟨sLin, hsLin⟩ := r.exists_extend
  refine ⟨ModuleCat.ofHom pK, ModuleCat.ofHom sLin, ?_, ?_⟩
  · ext x
    exact congrArg Subtype.val (hpK x)
  · ext x
    have hmem : X.hom.hom x ∈ LinearMap.range X.hom.hom := ⟨x, rfl⟩
    have hs1 : sLin (X.hom.hom x) = r ⟨X.hom.hom x, hmem⟩ := by
      have h := LinearMap.congr_fun hsLin ⟨X.hom.hom x, hmem⟩
      simpa using h
    have he1 : e (Submodule.Quotient.mk x) = ⟨X.hom.hom x, hmem⟩ := rfl
    have hr1 : r ⟨X.hom.hom x, hmem⟩ = q (Submodule.Quotient.mk x) := by
      rw [← he1]
      change q (e.symm (e (Submodule.Quotient.mk x))) = _
      rw [e.symm_apply_apply]
    change K.subtype (pK x) - x = sLin (X.hom.hom x)
    rw [hs1, hr1]
    rfl

private noncomputable def counitArrow (X : Arrow Vec) : vecToArrow.obj (kerFunctor.obj X) ⟶ X :=
  Arrow.homMk (ModuleCat.ofHom (LinearMap.ker X.hom.hom).subtype) 0 (by
    ext ⟨x, hx⟩
    change X.hom.hom x = 0
    exact LinearMap.mem_ker.mp hx)

private noncomputable def unitIso : 𝟭 (CategoryTheory.Quotient dualIdeal.toHomRel) ≅ quotToVec ⋙ vecToQuot :=
  (NatIso.ofComponents (fun Xq => by
    let X : Arrow Vec := Xq.as
    let α : vecToArrow.obj (kerFunctor.obj X) ⟶ X := counitArrow X
    have hsplit := exists_splitting X
    let π := hsplit.choose
    let s := hsplit.choose_spec.choose
    have hπ : ModuleCat.ofHom (LinearMap.ker X.hom.hom).subtype ≫ π = 𝟙 _ :=
      hsplit.choose_spec.choose_spec.1
    have hs : π ≫ ModuleCat.ofHom (LinearMap.ker X.hom.hom).subtype - 𝟙 X.left = X.hom ≫ s :=
      hsplit.choose_spec.choose_spec.2
    let β : X ⟶ vecToArrow.obj (kerFunctor.obj X) := Arrow.homMk π 0 (by ext x; rfl)
    exact
      { hom := (CategoryTheory.Quotient.functor dualIdeal.toHomRel).map α
        inv := (CategoryTheory.Quotient.functor dualIdeal.toHomRel).map β
        hom_inv_id := by
          change (CategoryTheory.Quotient.functor dualIdeal.toHomRel).map α ≫
            (CategoryTheory.Quotient.functor dualIdeal.toHomRel).map β =
            (CategoryTheory.Quotient.functor dualIdeal.toHomRel).map (𝟙 _)
          rw [← Functor.map_comp]
          apply congrArg (CategoryTheory.Quotient.functor dualIdeal.toHomRel).map
          apply Arrow.hom_ext
          · exact hπ
          · ext x; rfl
        inv_hom_id := by
          change (CategoryTheory.Quotient.functor dualIdeal.toHomRel).map β ≫
            (CategoryTheory.Quotient.functor dualIdeal.toHomRel).map α =
            (CategoryTheory.Quotient.functor dualIdeal.toHomRel).map (𝟙 _)
          rw [← Functor.map_comp]
          apply CategoryTheory.Quotient.sound
          exact ⟨s, hs⟩ })
    (fun {Xq Yq} fq => by
      obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor dualIdeal.toHomRel).map_surjective fq
      change (CategoryTheory.Quotient.functor dualIdeal.toHomRel).map (vecToArrow.map (kerFunctor.map f)) ≫
        (CategoryTheory.Quotient.functor dualIdeal.toHomRel).map (counitArrow Yq.as) =
        (CategoryTheory.Quotient.functor dualIdeal.toHomRel).map (counitArrow Xq.as) ≫
        (CategoryTheory.Quotient.functor dualIdeal.toHomRel).map f
      rw [← Functor.map_comp, ← Functor.map_comp]
      apply congrArg (CategoryTheory.Quotient.functor dualIdeal.toHomRel).map
      apply Arrow.hom_ext
      · rfl
      · change 0 ≫ (0 : ModuleCat.of ℝ PUnit ⟶ Yq.as.right) = (0 : ModuleCat.of ℝ PUnit ⟶ Xq.as.right) ≫ f.right
        simp)).symm

private noncomputable def quotEquivVec : CategoryTheory.Quotient dualIdeal.toHomRel ≌ Vec :=
  CategoryTheory.Equivalence.mk quotToVec vecToQuot unitIso counitIso

end OMA.S_mo_488526_Proof

theorem OMA.solution : type_of% @OMA.S_mo_488526.main := by
  refine ⟨OMA.S_mo_488526_Proof.Vec, inferInstance, inferInstance, OMA.S_mo_488526_Proof.dualIdeal,
    ?_, ?_, ?_, ?_⟩
  · let X : Arrow OMA.S_mo_488526_Proof.Vec :=
      Arrow.mk (0 : ModuleCat.of ℝ PUnit ⟶ ModuleCat.of ℝ ℝ)
    refine ⟨X, X, 𝟙 X, ?_, ⟨0, by ext x; rfl⟩⟩
    intro h0
    have h1 := congrArg (fun k : X ⟶ X => k.right.hom (1 : ℝ)) h0
    simp at h1
    norm_num at h1
  · let X : Arrow OMA.S_mo_488526_Proof.Vec :=
      Arrow.mk (0 : ModuleCat.of ℝ ℝ ⟶ ModuleCat.of ℝ PUnit)
    refine ⟨X, X, 𝟙 X, ?_⟩
    rintro ⟨s, hs⟩
    have h1 := congrArg (fun k : ModuleCat.of ℝ ℝ ⟶ ModuleCat.of ℝ ℝ => k.hom (1 : ℝ)) hs
    simp [X] at h1
  · have : Limits.HasColimitsOfShape Limits.WalkingParallelPair
        (CategoryTheory.Quotient OMA.S_mo_488526_Proof.dualIdeal.toHomRel) :=
      Adjunction.hasColimitsOfShape_of_equivalence OMA.S_mo_488526_Proof.quotEquivVec.functor
    exact ⟨fun f => inferInstance⟩
  · intro heq
    let X : Arrow OMA.S_mo_488526_Proof.Vec :=
      Arrow.mk (0 : ModuleCat.of ℝ PUnit ⟶ ModuleCat.of ℝ ℝ)
    have hmem : 𝟙 X ∈ OMA.S_mo_488526_Proof.dualIdeal.ideal X X :=
      ⟨0, by ext x; rfl⟩
    rw [heq] at hmem
    obtain ⟨d, hd⟩ := hmem
    have h1 := congrArg (fun k : ModuleCat.of ℝ ℝ ⟶ ModuleCat.of ℝ ℝ => k.hom (1 : ℝ)) hd
    simp [X] at h1
