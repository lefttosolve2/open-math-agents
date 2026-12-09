import OMAStatements.S_mo_351434

namespace OMA.P_mo_351434

open OMA.S_mo_351434

/-! ## Part 1: Natural Isomorphism Algebra & Equivalence Preservation -/

private def natIso_id {C D : SmallCat} (F : CatFunctor C D) : NatIso F F where
  hom A := D.id (F.obj A)
  inv A := D.id (F.obj A)
  hom_inv _ := D.id_comp _
  inv_hom _ := D.id_comp _
  naturality _ := (D.comp_id _).trans (D.id_comp _).symm

private def natIso_symm {C D : SmallCat} {F G : CatFunctor C D} (e : NatIso F G) :
    NatIso G F where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv
  naturality {A B} f := by
    calc D.comp (F.map f) (e.inv A)
        = D.comp (D.id (F.obj B)) (D.comp (F.map f) (e.inv A)) := (D.id_comp _).symm
      _ = D.comp (D.comp (e.inv B) (e.hom B)) (D.comp (F.map f) (e.inv A)) := by
          rw [e.inv_hom B]
      _ = D.comp (e.inv B) (D.comp (e.hom B) (D.comp (F.map f) (e.inv A))) :=
          D.comp_assoc _ _ _
      _ = D.comp (e.inv B) (D.comp (D.comp (e.hom B) (F.map f)) (e.inv A)) := by
          rw [D.comp_assoc]
      _ = D.comp (e.inv B) (D.comp (D.comp (G.map f) (e.hom A)) (e.inv A)) := by
          rw [e.naturality f]
      _ = D.comp (e.inv B) (D.comp (G.map f) (D.comp (e.hom A) (e.inv A))) := by
          rw [D.comp_assoc]
      _ = D.comp (e.inv B) (D.comp (G.map f) (D.id (G.obj A))) := by
          rw [e.hom_inv A]
      _ = D.comp (e.inv B) (G.map f) := by
          rw [D.comp_id]

private def natIso_trans {C D : SmallCat} {F G H : CatFunctor C D}
    (e₁ : NatIso F G) (e₂ : NatIso G H) : NatIso F H where
  hom A := D.comp (e₂.hom A) (e₁.hom A)
  inv A := D.comp (e₁.inv A) (e₂.inv A)
  hom_inv A := by
    calc D.comp (D.comp (e₂.hom A) (e₁.hom A)) (D.comp (e₁.inv A) (e₂.inv A))
        = D.comp (e₂.hom A) (D.comp (e₁.hom A) (D.comp (e₁.inv A) (e₂.inv A))) :=
          D.comp_assoc _ _ _
      _ = D.comp (e₂.hom A) (D.comp (D.comp (e₁.hom A) (e₁.inv A)) (e₂.inv A)) := by
          rw [D.comp_assoc]
      _ = D.comp (e₂.hom A) (D.comp (D.id (G.obj A)) (e₂.inv A)) := by
          rw [e₁.hom_inv A]
      _ = D.comp (e₂.hom A) (e₂.inv A) := by rw [D.id_comp]
      _ = D.id (H.obj A) := e₂.hom_inv A
  inv_hom A := by
    calc D.comp (D.comp (e₁.inv A) (e₂.inv A)) (D.comp (e₂.hom A) (e₁.hom A))
        = D.comp (e₁.inv A) (D.comp (e₂.inv A) (D.comp (e₂.hom A) (e₁.hom A))) :=
          D.comp_assoc _ _ _
      _ = D.comp (e₁.inv A) (D.comp (D.comp (e₂.inv A) (e₂.hom A)) (e₁.hom A)) := by
          rw [D.comp_assoc]
      _ = D.comp (e₁.inv A) (D.comp (D.id (G.obj A)) (e₁.hom A)) := by
          rw [e₂.inv_hom A]
      _ = D.comp (e₁.inv A) (e₁.hom A) := by rw [D.id_comp]
      _ = D.id (F.obj A) := e₁.inv_hom A
  naturality {A B} f := by
    calc D.comp (H.map f) (D.comp (e₂.hom A) (e₁.hom A))
        = D.comp (D.comp (H.map f) (e₂.hom A)) (e₁.hom A) := (D.comp_assoc _ _ _).symm
      _ = D.comp (D.comp (e₂.hom B) (G.map f)) (e₁.hom A) := by rw [e₂.naturality f]
      _ = D.comp (e₂.hom B) (D.comp (G.map f) (e₁.hom A)) := D.comp_assoc _ _ _
      _ = D.comp (e₂.hom B) (D.comp (e₁.hom B) (F.map f)) := by rw [e₁.naturality f]
      _ = D.comp (D.comp (e₂.hom B) (e₁.hom B)) (F.map f) := (D.comp_assoc _ _ _).symm

private def natIso_whisker_left {C D E : SmallCat} (H : CatFunctor D E)
    {F G : CatFunctor C D} (e : NatIso F G) :
    NatIso (CatFunctor.comp H F) (CatFunctor.comp H G) where
  hom A := H.map (e.hom A)
  inv A := H.map (e.inv A)
  hom_inv A := by
    dsimp only [CatFunctor.comp]
    rw [← H.map_comp, e.hom_inv A, H.map_id]
  inv_hom A := by
    dsimp only [CatFunctor.comp]
    rw [← H.map_comp, e.inv_hom A, H.map_id]
  naturality f := by
    dsimp only [CatFunctor.comp]
    rw [← H.map_comp, ← H.map_comp, e.naturality f]

private def natIso_whisker_right {C D E : SmallCat} {F G : CatFunctor D E}
    (e : NatIso F G) (H : CatFunctor C D) :
    NatIso (CatFunctor.comp F H) (CatFunctor.comp G H) where
  hom A := e.hom (H.obj A)
  inv A := e.inv (H.obj A)
  hom_inv A := e.hom_inv (H.obj A)
  inv_hom A := e.inv_hom (H.obj A)
  naturality f := e.naturality (H.map f)

private theorem isEquiv_of_natIso {C D : SmallCat} {F G : CatFunctor C D}
    (e : NatIso F G) (hF : IsEquiv F) : IsEquiv G := by
  rcases hF with ⟨H, ⟨η⟩, ⟨ε⟩⟩
  refine ⟨H, ⟨?_⟩, ⟨?_⟩⟩
  · exact natIso_trans η (natIso_whisker_left H e)
  · exact natIso_trans (natIso_whisker_right (natIso_symm e) H) ε

/-! ## Part 2: Uniqueness of Left Adjoints & Equivalences as Left Adjoints -/

private def leftAdjoint_unique {C D : SmallCat} (R : CatFunctor C D)
    (L₁ L₂ : CatFunctor D C) (a₁ : Adjunction L₁ R) (a₂ : Adjunction L₂ R) :
    NatIso L₁ L₂ where
  hom B := (a₁.homEquiv B (L₂.obj B)).symm (a₂.homEquiv B (L₂.obj B) (C.id (L₂.obj B)))
  inv B := (a₂.homEquiv B (L₁.obj B)).symm (a₁.homEquiv B (L₁.obj B) (C.id (L₁.obj B)))
  hom_inv B := by
    apply (a₂.homEquiv B (L₂.obj B)).injective
    rw [a₂.nat_right, Equiv.apply_symm_apply, ← a₁.nat_right, C.comp_id, Equiv.apply_symm_apply]
  inv_hom B := by
    apply (a₁.homEquiv B (L₁.obj B)).injective
    rw [a₁.nat_right, Equiv.apply_symm_apply, ← a₂.nat_right, C.comp_id, Equiv.apply_symm_apply]
  naturality {B₁ B₂} f := by
    apply (a₁.homEquiv B₁ (L₂.obj B₂)).injective
    calc a₁.homEquiv B₁ (L₂.obj B₂)
          (C.comp (L₂.map f) ((a₁.homEquiv B₁ (L₂.obj B₁)).symm (a₂.homEquiv B₁ (L₂.obj B₁) (C.id (L₂.obj B₁)))))
        = D.comp (R.map (L₂.map f))
            (a₁.homEquiv B₁ (L₂.obj B₁) ((a₁.homEquiv B₁ (L₂.obj B₁)).symm (a₂.homEquiv B₁ (L₂.obj B₁) (C.id (L₂.obj B₁))))) :=
          a₁.nat_right _ _
      _ = D.comp (R.map (L₂.map f)) (a₂.homEquiv B₁ (L₂.obj B₁) (C.id (L₂.obj B₁))) := by
          rw [Equiv.apply_symm_apply]
      _ = a₂.homEquiv B₁ (L₂.obj B₂) (C.comp (L₂.map f) (C.id (L₂.obj B₁))) :=
          (a₂.nat_right _ _).symm
      _ = a₂.homEquiv B₁ (L₂.obj B₂) (L₂.map f) := by rw [C.comp_id]
      _ = a₂.homEquiv B₁ (L₂.obj B₂) (C.comp (C.id (L₂.obj B₂)) (L₂.map f)) := by rw [C.id_comp]
      _ = D.comp (a₂.homEquiv B₂ (L₂.obj B₂) (C.id (L₂.obj B₂))) f := a₂.nat_left _ _
      _ = D.comp (a₁.homEquiv B₂ (L₂.obj B₂)
            ((a₁.homEquiv B₂ (L₂.obj B₂)).symm (a₂.homEquiv B₂ (L₂.obj B₂) (C.id (L₂.obj B₂))))) f := by
          rw [Equiv.apply_symm_apply]
      _ = a₁.homEquiv B₁ (L₂.obj B₂)
            (C.comp ((a₁.homEquiv B₂ (L₂.obj B₂)).symm (a₂.homEquiv B₂ (L₂.obj B₂) (C.id (L₂.obj B₂)))) (L₁.map f)) :=
          (a₁.nat_left _ _).symm

private theorem equiv_map_inj {C D : SmallCat} (F : CatFunctor C D) (G : CatFunctor D C)
    (η : NatIso (CatFunctor.id C) (CatFunctor.comp G F))
    {A₁ A₂ : C.Obj} {f₁ f₂ : C.Hom A₁ A₂} (h : F.map f₁ = F.map f₂) : f₁ = f₂ := by
  let ηh1 : C.Hom A₁ (G.obj (F.obj A₁)) := η.hom A₁
  let ηh2 : C.Hom A₂ (G.obj (F.obj A₂)) := η.hom A₂
  let ηi2 : C.Hom (G.obj (F.obj A₂)) A₂ := η.inv A₂
  have hG : G.map (F.map f₁) = G.map (F.map f₂) := congrArg G.map h
  have h1 : C.comp ηh2 f₁ = C.comp (G.map (F.map f₁)) ηh1 := (η.naturality f₁).symm
  have h2 : C.comp ηh2 f₂ = C.comp (G.map (F.map f₂)) ηh1 := (η.naturality f₂).symm
  have h3 : C.comp ηh2 f₁ = C.comp ηh2 f₂ :=
    h1.trans ((congrArg (fun k => C.comp k ηh1) hG).trans h2.symm)
  have hinv : C.comp ηi2 ηh2 = C.id A₂ := η.inv_hom A₂
  calc f₁ = C.comp (C.id A₂) f₁ := (C.id_comp _).symm
    _ = C.comp (C.comp ηi2 ηh2) f₁ := by rw [hinv]
    _ = C.comp ηi2 (C.comp ηh2 f₁) := C.comp_assoc _ _ _
    _ = C.comp ηi2 (C.comp ηh2 f₂) := by rw [h3]
    _ = C.comp (C.comp ηi2 ηh2) f₂ := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.id A₂) f₂ := by rw [hinv]
    _ = f₂ := C.id_comp _

private def equiv_map_equiv {C D : SmallCat} (R : CatFunctor C D) (G : CatFunctor D C)
    (η : NatIso (CatFunctor.id C) (CatFunctor.comp G R))
    (ε : NatIso (CatFunctor.comp R G) (CatFunctor.id D))
    (A₁ A₂ : C.Obj) : C.Hom A₁ A₂ ≃ D.Hom (R.obj A₁) (R.obj A₂) where
  toFun f := R.map f
  invFun k := C.comp (η.inv A₂) (C.comp (G.map k) (η.hom A₁))
  left_inv f := by
    let ηh1 : C.Hom A₁ (G.obj (R.obj A₁)) := η.hom A₁
    let ηh2 : C.Hom A₂ (G.obj (R.obj A₂)) := η.hom A₂
    let ηi2 : C.Hom (G.obj (R.obj A₂)) A₂ := η.inv A₂
    have hnat : C.comp (G.map (R.map f)) ηh1 = C.comp ηh2 f := η.naturality f
    have hinv : C.comp ηi2 ηh2 = C.id A₂ := η.inv_hom A₂
    change C.comp ηi2 (C.comp (G.map (R.map f)) ηh1) = f
    rw [hnat, ← C.comp_assoc, hinv, C.id_comp]
  right_inv k := by
    let ηh1 : C.Hom A₁ (G.obj (R.obj A₁)) := η.hom A₁
    let ηi1 : C.Hom (G.obj (R.obj A₁)) A₁ := η.inv A₁
    let ηh2 : C.Hom A₂ (G.obj (R.obj A₂)) := η.hom A₂
    let ηi2 : C.Hom (G.obj (R.obj A₂)) A₂ := η.inv A₂
    change R.map (C.comp ηi2 (C.comp (G.map k) ηh1)) = k
    apply equiv_map_inj G R (natIso_symm ε)
    have hnat : C.comp (G.map (R.map (C.comp ηi2 (C.comp (G.map k) ηh1)))) ηh1 =
        C.comp ηh2 (C.comp ηi2 (C.comp (G.map k) ηh1)) := η.naturality _
    have hhi2 : C.comp ηh2 ηi2 = C.id (G.obj (R.obj A₂)) := η.hom_inv A₂
    have hhi1 : C.comp ηh1 ηi1 = C.id (G.obj (R.obj A₁)) := η.hom_inv A₁
    have hsimp : C.comp ηh2 (C.comp ηi2 (C.comp (G.map k) ηh1)) = C.comp (G.map k) ηh1 := by
      rw [← C.comp_assoc, hhi2, C.id_comp]
    have heq : C.comp (G.map (R.map (C.comp ηi2 (C.comp (G.map k) ηh1)))) ηh1 =
        C.comp (G.map k) ηh1 := hnat.trans hsimp
    calc G.map (R.map (C.comp ηi2 (C.comp (G.map k) ηh1)))
        = C.comp (G.map (R.map (C.comp ηi2 (C.comp (G.map k) ηh1)))) (C.id (G.obj (R.obj A₁))) :=
          (C.comp_id _).symm
      _ = C.comp (G.map (R.map (C.comp ηi2 (C.comp (G.map k) ηh1)))) (C.comp ηh1 ηi1) := by
          rw [hhi1]
      _ = C.comp (C.comp (G.map (R.map (C.comp ηi2 (C.comp (G.map k) ηh1)))) ηh1) ηi1 :=
          (C.comp_assoc _ _ _).symm
      _ = C.comp (C.comp (G.map k) ηh1) ηi1 := by rw [heq]
      _ = C.comp (G.map k) (C.comp ηh1 ηi1) := C.comp_assoc _ _ _
      _ = C.comp (G.map k) (C.id (G.obj (R.obj A₁))) := by rw [hhi1]
      _ = G.map k := C.comp_id _

private def equiv_has_leftAdjoint {C D : SmallCat} (R : CatFunctor C D) (G : CatFunctor D C)
    (η : NatIso (CatFunctor.id C) (CatFunctor.comp G R))
    (ε : NatIso (CatFunctor.comp R G) (CatFunctor.id D)) :
    Adjunction G R where
  homEquiv B A :=
    (equiv_map_equiv R G η ε (G.obj B) A).trans
      { toFun := fun k => D.comp k (ε.inv B)
        invFun := fun g => D.comp g (ε.hom B)
        left_inv := fun k => by
          let εh : D.Hom (R.obj (G.obj B)) B := ε.hom B
          let εi : D.Hom B (R.obj (G.obj B)) := ε.inv B
          have h : D.comp εi εh = D.id (R.obj (G.obj B)) := ε.inv_hom B
          change D.comp (D.comp k εi) εh = k
          rw [D.comp_assoc, h, D.comp_id]
        right_inv := fun g => by
          let εh : D.Hom (R.obj (G.obj B)) B := ε.hom B
          let εi : D.Hom B (R.obj (G.obj B)) := ε.inv B
          have h : D.comp εh εi = D.id B := ε.hom_inv B
          change D.comp (D.comp g εh) εi = g
          rw [D.comp_assoc, h, D.comp_id] }
  nat_left {B₁ B₂ A} g f := by
    let εi1 : D.Hom B₁ (R.obj (G.obj B₁)) := ε.inv B₁
    let εi2 : D.Hom B₂ (R.obj (G.obj B₂)) := ε.inv B₂
    have hnat : D.comp (R.map (G.map g)) εi1 = D.comp εi2 g := (natIso_symm ε).naturality g
    change D.comp (R.map (C.comp f (G.map g))) εi1 = D.comp (D.comp (R.map f) εi2) g
    rw [R.map_comp, D.comp_assoc, hnat, ← D.comp_assoc]
  nat_right {B A₁ A₂} h f := by
    let εi : D.Hom B (R.obj (G.obj B)) := ε.inv B
    change D.comp (R.map (C.comp h f)) εi = D.comp (R.map h) (D.comp (R.map f) εi)
    rw [R.map_comp, D.comp_assoc]

private theorem isEquiv_of_leftAdjoint {C D : SmallCat} {L : CatFunctor D C}
    {R : CatFunctor C D} (a : Adjunction L R) (hR : IsEquiv R) : IsEquiv L := by
  rcases hR with ⟨G, ⟨η⟩, ⟨ε⟩⟩
  have aG : Adjunction G R := equiv_has_leftAdjoint R G η ε
  have hG : IsEquiv G := ⟨R, ⟨natIso_symm ε⟩, ⟨natIso_symm η⟩⟩
  exact isEquiv_of_natIso (leftAdjoint_unique R G L aG a) hG

/-! ## Part 3: Contravariant Duality Hom-Equivalences & Conjugate Equivalences -/

private theorem dual_ddual_inv_nat {C : SmallCat} (d : ContravariantDuality C)
    {A B : C.Obj} (f : C.Hom A B) :
    C.comp (d.ddual_inv B) (d.map (d.map f)) = C.comp f (d.ddual_inv A) := by
  calc C.comp (d.ddual_inv B) (d.map (d.map f))
      = C.comp (C.comp (d.ddual_inv B) (d.map (d.map f))) (C.id (d.obj (d.obj A))) :=
        (C.comp_id _).symm
    _ = C.comp (C.comp (d.ddual_inv B) (d.map (d.map f))) (C.comp (d.ddual_hom A) (d.ddual_inv A)) := by
        rw [d.ddual_hom_inv A]
    _ = C.comp (d.ddual_inv B) (C.comp (C.comp (d.map (d.map f)) (d.ddual_hom A)) (d.ddual_inv A)) := by
        rw [C.comp_assoc, C.comp_assoc]
    _ = C.comp (d.ddual_inv B) (C.comp (C.comp (d.ddual_hom B) f) (d.ddual_inv A)) := by
        rw [d.ddual_nat f]
    _ = C.comp (C.comp (d.ddual_inv B) (d.ddual_hom B)) (C.comp f (d.ddual_inv A)) := by
        rw [C.comp_assoc, C.comp_assoc]
    _ = C.comp (C.id B) (C.comp f (d.ddual_inv A)) := by rw [d.ddual_inv_hom B]
    _ = C.comp f (d.ddual_inv A) := C.id_comp _

private theorem dual_map_inj {C : SmallCat} (d : ContravariantDuality C)
    {A B : C.Obj} {f₁ f₂ : C.Hom A B} (h : d.map f₁ = d.map f₂) : f₁ = f₂ := by
  have h2 : d.map (d.map f₁) = d.map (d.map f₂) := congrArg d.map h
  calc f₁ = C.comp (C.id B) f₁ := (C.id_comp _).symm
    _ = C.comp (C.comp (d.ddual_inv B) (d.ddual_hom B)) f₁ := by rw [d.ddual_inv_hom B]
    _ = C.comp (d.ddual_inv B) (C.comp (d.ddual_hom B) f₁) := C.comp_assoc _ _ _
    _ = C.comp (d.ddual_inv B) (C.comp (d.map (d.map f₁)) (d.ddual_hom A)) := by
        rw [← d.ddual_nat f₁]
    _ = C.comp (d.ddual_inv B) (C.comp (d.map (d.map f₂)) (d.ddual_hom A)) := by
        rw [h2]
    _ = C.comp (d.ddual_inv B) (C.comp (d.ddual_hom B) f₂) := by
        rw [d.ddual_nat f₂]
    _ = C.comp (C.comp (d.ddual_inv B) (d.ddual_hom B)) f₂ := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.id B) f₂ := by rw [d.ddual_inv_hom B]
    _ = f₂ := C.id_comp _

private def dual_map_equiv {C : SmallCat} (d : ContravariantDuality C) (A B : C.Obj) :
    C.Hom A B ≃ C.Hom (d.obj B) (d.obj A) where
  toFun f := d.map f
  invFun g := C.comp (d.ddual_inv B) (C.comp (d.map g) (d.ddual_hom A))
  left_inv f := by
    dsimp only
    rw [d.ddual_nat f, ← C.comp_assoc, d.ddual_inv_hom B, C.id_comp]
  right_inv g := by
    dsimp only
    apply dual_map_inj d
    have hnat : C.comp (d.map (d.map (C.comp (d.ddual_inv B) (C.comp (d.map g) (d.ddual_hom A)))))
        (d.ddual_hom A) = C.comp (d.map g) (d.ddual_hom A) := by
      rw [d.ddual_nat, ← C.comp_assoc, d.ddual_hom_inv B, C.id_comp]
    calc d.map (d.map (C.comp (d.ddual_inv B) (C.comp (d.map g) (d.ddual_hom A))))
        = C.comp (d.map (d.map (C.comp (d.ddual_inv B) (C.comp (d.map g) (d.ddual_hom A)))))
            (C.id (d.obj (d.obj A))) := (C.comp_id _).symm
      _ = C.comp (d.map (d.map (C.comp (d.ddual_inv B) (C.comp (d.map g) (d.ddual_hom A)))))
            (C.comp (d.ddual_hom A) (d.ddual_inv A)) := by rw [d.ddual_hom_inv A]
      _ = C.comp (C.comp (d.map (d.map (C.comp (d.ddual_inv B) (C.comp (d.map g) (d.ddual_hom A)))))
            (d.ddual_hom A)) (d.ddual_inv A) := (C.comp_assoc _ _ _).symm
      _ = C.comp (C.comp (d.map g) (d.ddual_hom A)) (d.ddual_inv A) := by rw [hnat]
      _ = C.comp (d.map g) (C.comp (d.ddual_hom A) (d.ddual_inv A)) := C.comp_assoc _ _ _
      _ = C.comp (d.map g) (C.id (d.obj (d.obj A))) := by rw [d.ddual_hom_inv A]
      _ = d.map g := C.comp_id _

private def dual_homEquiv {C : SmallCat} (d : ContravariantDuality C) (X Y : C.Obj) :
    C.Hom (d.obj X) Y ≃ C.Hom (d.obj Y) X :=
  (dual_map_equiv d (d.obj X) Y).trans
    { toFun := fun k => C.comp (d.ddual_inv X) k
      invFun := fun g => C.comp (d.ddual_hom X) g
      left_inv := fun k => by dsimp only; rw [← C.comp_assoc, d.ddual_hom_inv X, C.id_comp]
      right_inv := fun g => by dsimp only; rw [← C.comp_assoc, d.ddual_inv_hom X, C.id_comp] }

private def dual_conj_functor {C D : SmallCat}
    (dC : ContravariantDuality C) (dD : ContravariantDuality D)
    (F : CatFunctor C D) : CatFunctor C D where
  obj A := dD.obj (F.obj (dC.obj A))
  map f := dD.map (F.map (dC.map f))
  map_id A := by rw [dC.map_id, F.map_id, dD.map_id]
  map_comp g f := by rw [dC.map_comp, F.map_comp, dD.map_comp]

private theorem isEquiv_of_dual_conj {C D : SmallCat}
    (dC : ContravariantDuality C) (dD : ContravariantDuality D)
    (F : CatFunctor C D)
    (h : IsEquiv (dual_conj_functor dC dD F)) : IsEquiv F := by
  rcases h with ⟨G, ⟨η⟩, ⟨ε⟩⟩
  let H : CatFunctor D C := dual_conj_functor dD dC G
  refine ⟨H, ⟨?_⟩, ⟨?_⟩⟩
  · -- NatIso (id C) (H ∘ F)
    refine
      { hom := fun A =>
          C.comp (dC.map (G.map (dD.map (F.map (dC.ddual_inv A)))))
            (C.comp (dC.map (η.inv (dC.obj A))) (dC.ddual_hom A))
        inv := fun A =>
          C.comp (dC.ddual_inv A)
            (C.comp (dC.map (η.hom (dC.obj A)))
              (dC.map (G.map (dD.map (F.map (dC.ddual_hom A))))))
        hom_inv := fun A => ?_
        inv_hom := fun A => ?_
        naturality := fun {A B} f => ?_ }
    · -- hom_inv
      let ηh : C.Hom (dC.obj A) (G.obj (dD.obj (F.obj (dC.obj (dC.obj A))))) := η.hom (dC.obj A)
      let ηi : C.Hom (G.obj (dD.obj (F.obj (dC.obj (dC.obj A))))) (dC.obj A) := η.inv (dC.obj A)
      have hηhi : C.comp ηh ηi = C.id (G.obj (dD.obj (F.obj (dC.obj (dC.obj A))))) := η.hom_inv (dC.obj A)
      change C.comp (C.comp (dC.map (G.map (dD.map (F.map (dC.ddual_inv A)))))
          (C.comp (dC.map ηi) (dC.ddual_hom A)))
        (C.comp (dC.ddual_inv A)
          (C.comp (dC.map ηh) (dC.map (G.map (dD.map (F.map (dC.ddual_hom A))))))) =
        C.id (dC.obj (G.obj (dD.obj (F.obj A))))
      rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (dC.ddual_hom A), dC.ddual_hom_inv A,
          C.id_comp, ← C.comp_assoc (dC.map ηi), ← dC.map_comp, hηhi, dC.map_id, C.id_comp,
          ← dC.map_comp, ← G.map_comp, ← dD.map_comp, ← F.map_comp,
          dC.ddual_inv_hom A, F.map_id, dD.map_id, G.map_id, dC.map_id]
    · -- inv_hom
      let ηh : C.Hom (dC.obj A) (G.obj (dD.obj (F.obj (dC.obj (dC.obj A))))) := η.hom (dC.obj A)
      let ηi : C.Hom (G.obj (dD.obj (F.obj (dC.obj (dC.obj A))))) (dC.obj A) := η.inv (dC.obj A)
      have hηih : C.comp ηi ηh = C.id (dC.obj A) := η.inv_hom (dC.obj A)
      change C.comp (C.comp (dC.ddual_inv A)
          (C.comp (dC.map ηh) (dC.map (G.map (dD.map (F.map (dC.ddual_hom A)))))))
        (C.comp (dC.map (G.map (dD.map (F.map (dC.ddual_inv A)))))
          (C.comp (dC.map ηi) (dC.ddual_hom A))) = C.id A
      rw [C.comp_assoc, C.comp_assoc,
          ← C.comp_assoc (dC.map (G.map (dD.map (F.map (dC.ddual_hom A))))),
          ← dC.map_comp, ← G.map_comp, ← dD.map_comp, ← F.map_comp,
          dC.ddual_hom_inv A, F.map_id, dD.map_id, G.map_id, dC.map_id, C.id_comp,
          ← C.comp_assoc (dC.map ηh), ← dC.map_comp, hηih, dC.map_id, C.id_comp,
          dC.ddual_inv_hom A]
    · -- naturality
      let ηiA : C.Hom (G.obj (dD.obj (F.obj (dC.obj (dC.obj A))))) (dC.obj A) := η.inv (dC.obj A)
      let ηiB : C.Hom (G.obj (dD.obj (F.obj (dC.obj (dC.obj B))))) (dC.obj B) := η.inv (dC.obj B)
      have h1 : C.comp f (dC.ddual_inv A) = C.comp (dC.ddual_inv B) (dC.map (dC.map f)) :=
        (dual_ddual_inv_nat dC f).symm
      have h2 : C.comp (dC.map f) ηiB =
          C.comp ηiA (G.map (dD.map (F.map (dC.map (dC.map f))))) :=
        (natIso_symm η).naturality (dC.map f)
      change C.comp (dC.map (G.map (dD.map (F.map f))))
          (C.comp (dC.map (G.map (dD.map (F.map (dC.ddual_inv A)))))
            (C.comp (dC.map ηiA) (dC.ddual_hom A))) =
        C.comp (C.comp (dC.map (G.map (dD.map (F.map (dC.ddual_inv B)))))
          (C.comp (dC.map ηiB) (dC.ddual_hom B))) f
      rw [← C.comp_assoc, ← dC.map_comp, ← G.map_comp, ← dD.map_comp, ← F.map_comp,
          h1, F.map_comp, dD.map_comp, G.map_comp, dC.map_comp,
          C.comp_assoc, ← C.comp_assoc (dC.map (G.map (dD.map (F.map (dC.map (dC.map f)))))),
          ← dC.map_comp, ← h2, dC.map_comp, C.comp_assoc, dC.ddual_nat f,
          ← C.comp_assoc, ← C.comp_assoc, C.comp_assoc (dC.map (G.map (dD.map (F.map (dC.ddual_inv B)))))]
  · -- NatIso (F ∘ H) (id D)
    refine
      { hom := fun B =>
          D.comp (dD.ddual_inv B)
            (D.comp (dD.map (ε.inv (dD.obj B))) (dD.ddual_hom (F.obj (H.obj B))))
        inv := fun B =>
          D.comp (dD.ddual_inv (F.obj (H.obj B)))
            (D.comp (dD.map (ε.hom (dD.obj B))) (dD.ddual_hom B))
        hom_inv := fun B => ?_
        inv_hom := fun B => ?_
        naturality := fun {B₁ B₂} g => ?_ }
    · -- hom_inv
      let εh : D.Hom (dD.obj (F.obj (H.obj B))) (dD.obj B) := ε.hom (dD.obj B)
      let εi : D.Hom (dD.obj B) (dD.obj (F.obj (H.obj B))) := ε.inv (dD.obj B)
      have hεhi : D.comp εh εi = D.id (dD.obj B) := ε.hom_inv (dD.obj B)
      change D.comp (D.comp (dD.ddual_inv B) (D.comp (dD.map εi) (dD.ddual_hom (F.obj (H.obj B)))))
          (D.comp (dD.ddual_inv (F.obj (H.obj B))) (D.comp (dD.map εh) (dD.ddual_hom B))) = D.id B
      rw [D.comp_assoc, D.comp_assoc, ← D.comp_assoc (dD.ddual_hom (F.obj (H.obj B))),
          dD.ddual_hom_inv (F.obj (H.obj B)), D.id_comp, ← D.comp_assoc (dD.map εi),
          ← dD.map_comp, hεhi, dD.map_id, D.id_comp, dD.ddual_inv_hom B]
    · -- inv_hom
      let εh : D.Hom (dD.obj (F.obj (H.obj B))) (dD.obj B) := ε.hom (dD.obj B)
      let εi : D.Hom (dD.obj B) (dD.obj (F.obj (H.obj B))) := ε.inv (dD.obj B)
      have hεih : D.comp εi εh = D.id (dD.obj (F.obj (H.obj B))) := ε.inv_hom (dD.obj B)
      change D.comp (D.comp (dD.ddual_inv (F.obj (H.obj B))) (D.comp (dD.map εh) (dD.ddual_hom B)))
          (D.comp (dD.ddual_inv B) (D.comp (dD.map εi) (dD.ddual_hom (F.obj (H.obj B))))) =
        D.id (F.obj (H.obj B))
      rw [D.comp_assoc, D.comp_assoc, ← D.comp_assoc (dD.ddual_hom B),
          dD.ddual_hom_inv B, D.id_comp, ← D.comp_assoc (dD.map εh),
          ← dD.map_comp, hεih, dD.map_id, D.id_comp, dD.ddual_inv_hom (F.obj (H.obj B))]
    · -- naturality
      let εi1 : D.Hom (dD.obj B₁) (dD.obj (F.obj (H.obj B₁))) := ε.inv (dD.obj B₁)
      let εi2 : D.Hom (dD.obj B₂) (dD.obj (F.obj (H.obj B₂))) := ε.inv (dD.obj B₂)
      have hε : D.comp (dD.map (F.map (H.map g))) εi2 = D.comp εi1 (dD.map g) :=
        (natIso_symm ε).naturality (dD.map g)
      change D.comp g (D.comp (dD.ddual_inv B₁) (D.comp (dD.map εi1) (dD.ddual_hom (F.obj (H.obj B₁))))) =
        D.comp (D.comp (dD.ddual_inv B₂) (D.comp (dD.map εi2) (dD.ddual_hom (F.obj (H.obj B₂)))))
          (F.map (H.map g))
      rw [← D.comp_assoc, ← dual_ddual_inv_nat dD g, D.comp_assoc,
          ← D.comp_assoc (dD.map (dD.map g)), ← dD.map_comp, ← hε, dD.map_comp,
          D.comp_assoc, dD.ddual_nat (F.map (H.map g)), ← D.comp_assoc, ← D.comp_assoc,
          D.comp_assoc (dD.ddual_inv B₂)]

/-! ## Part 4: Fourier–Mukai Left Adjoints & Bidirectional Equivalence -/

private theorem adj_symm_nat_left {C D : SmallCat} {L : CatFunctor D C} {R : CatFunctor C D}
    (a : Adjunction L R) {B₁ B₂ : D.Obj} {A : C.Obj}
    (g : D.Hom B₁ B₂) (k : D.Hom B₂ (R.obj A)) :
    (a.homEquiv B₁ A).symm (D.comp k g) = C.comp ((a.homEquiv B₂ A).symm k) (L.map g) := by
  apply (a.homEquiv B₁ A).injective
  rw [Equiv.apply_symm_apply, a.nat_left, Equiv.apply_symm_apply]

private theorem adj_symm_nat_right {C D : SmallCat} {L : CatFunctor D C} {R : CatFunctor C D}
    (a : Adjunction L R) {B : D.Obj} {A₁ A₂ : C.Obj}
    (h : C.Hom A₁ A₂) (k : D.Hom B (R.obj A₁)) :
    (a.homEquiv B A₂).symm (D.comp (R.map h) k) = C.comp h ((a.homEquiv B A₁).symm k) := by
  apply (a.homEquiv B A₂).injective
  rw [Equiv.apply_symm_apply, a.nat_right, Equiv.apply_symm_apply]

private theorem transpose_symm_nat_X (S : DualizableSpan)
    {A₁ A₂ : S.span.CX.Obj} {B : S.span.CY.Obj}
    (f : S.span.CX.Hom A₁ A₂)
    (β : S.span.CZ.Hom (S.span.pStar.obj (S.dualX.obj A₁)) (S.span.actRight.obj (S.dualY.obj B))) :
    (S.transpose A₂ B).symm (S.span.CZ.comp β (S.span.pStar.map (S.dualX.map f))) =
      S.span.CZ.comp (S.span.actLeft.map f) ((S.transpose A₁ B).symm β) := by
  apply (S.transpose A₂ B).injective
  rw [Equiv.apply_symm_apply, S.transpose_nat_X, Equiv.apply_symm_apply]

private theorem transpose_symm_nat_Y (S : DualizableSpan)
    {A : S.span.CX.Obj} {B₁ B₂ : S.span.CY.Obj}
    (g : S.span.CY.Hom B₁ B₂)
    (β : S.span.CZ.Hom (S.span.pStar.obj (S.dualX.obj A)) (S.span.actRight.obj (S.dualY.obj B₂))) :
    (S.transpose A B₁).symm (S.span.CZ.comp (S.span.actRight.map (S.dualY.map g)) β) =
      S.span.CZ.comp ((S.transpose A B₂).symm β) (S.span.qStar.map g) := by
  apply (S.transpose A B₁).injective
  rw [Equiv.apply_symm_apply, S.transpose_nat_Y, Equiv.apply_symm_apply]

private def leftAdjXY_adj (S : DualizableSpan) :
    Adjunction (leftAdjXY S) (phiXY S.span) where
  homEquiv B A :=
    (((dual_homEquiv S.dualX ((phiYX S.span).obj (S.dualY.obj B)) A).trans
      (S.span.pAdj.homEquiv (S.dualX.obj A) (S.span.actRight.obj (S.dualY.obj B))).symm).trans
      (S.transpose A B).symm).trans
      (S.span.qAdj.homEquiv B (S.span.actLeft.obj A))
  nat_left {B₁ B₂ A} g f := by
    let f' : S.span.CX.Hom (S.dualX.obj (S.span.pLower.obj (S.span.actRight.obj (S.dualY.obj B₂)))) A := f
    change (S.span.qAdj.homEquiv B₁ (S.span.actLeft.obj A))
      ((S.transpose A B₁).symm
        ((S.span.pAdj.homEquiv (S.dualX.obj A) (S.span.actRight.obj (S.dualY.obj B₁))).symm
          (S.span.CX.comp (S.dualX.ddual_inv (S.span.pLower.obj (S.span.actRight.obj (S.dualY.obj B₁))))
            (S.dualX.map (S.span.CX.comp f' (S.dualX.map (S.span.pLower.map (S.span.actRight.map (S.dualY.map g))))))))) =
      S.span.CY.comp
        ((S.span.qAdj.homEquiv B₂ (S.span.actLeft.obj A))
          ((S.transpose A B₂).symm
            ((S.span.pAdj.homEquiv (S.dualX.obj A) (S.span.actRight.obj (S.dualY.obj B₂))).symm
              (S.span.CX.comp (S.dualX.ddual_inv (S.span.pLower.obj (S.span.actRight.obj (S.dualY.obj B₂))))
                (S.dualX.map f'))))) g
    rw [S.dualX.map_comp, ← S.span.CX.comp_assoc,
        dual_ddual_inv_nat S.dualX (S.span.pLower.map (S.span.actRight.map (S.dualY.map g))),
        S.span.CX.comp_assoc,
        adj_symm_nat_right S.span.pAdj, transpose_symm_nat_Y S, S.span.qAdj.nat_left]
  nat_right {B A₁ A₂} h f := by
    let f' : S.span.CX.Hom (S.dualX.obj (S.span.pLower.obj (S.span.actRight.obj (S.dualY.obj B)))) A₁ := f
    change (S.span.qAdj.homEquiv B (S.span.actLeft.obj A₂))
      ((S.transpose A₂ B).symm
        ((S.span.pAdj.homEquiv (S.dualX.obj A₂) (S.span.actRight.obj (S.dualY.obj B))).symm
          (S.span.CX.comp (S.dualX.ddual_inv (S.span.pLower.obj (S.span.actRight.obj (S.dualY.obj B))))
            (S.dualX.map (S.span.CX.comp h f'))))) =
      S.span.CY.comp (S.span.qLower.map (S.span.actLeft.map h))
        ((S.span.qAdj.homEquiv B (S.span.actLeft.obj A₁))
          ((S.transpose A₁ B).symm
            ((S.span.pAdj.homEquiv (S.dualX.obj A₁) (S.span.actRight.obj (S.dualY.obj B))).symm
              (S.span.CX.comp (S.dualX.ddual_inv (S.span.pLower.obj (S.span.actRight.obj (S.dualY.obj B))))
                (S.dualX.map f')))))
    rw [S.dualX.map_comp, ← S.span.CX.comp_assoc,
        adj_symm_nat_left S.span.pAdj, transpose_symm_nat_X S, S.span.qAdj.nat_right]

private def leftAdjYX_adj (S : DualizableSpan) :
    Adjunction (leftAdjYX S) (phiYX S.span) where
  homEquiv A B :=
    ((((dual_homEquiv S.dualY ((phiXY S.span).obj (S.dualX.obj A)) B).trans
      (S.span.qAdj.homEquiv (S.dualY.obj B) (S.span.actLeft.obj (S.dualX.obj A))).symm).trans
      (S.transpose (S.dualX.obj A) (S.dualY.obj B))).trans
      (S.span.pAdj.homEquiv (S.dualX.obj (S.dualX.obj A))
        (S.span.actRight.obj (S.dualY.obj (S.dualY.obj B))))).trans
      { toFun := fun k =>
          S.span.CX.comp (S.span.pLower.map (S.span.actRight.map (S.dualY.ddual_inv B)))
            (S.span.CX.comp k (S.dualX.ddual_hom A))
        invFun := fun k =>
          S.span.CX.comp (S.span.pLower.map (S.span.actRight.map (S.dualY.ddual_hom B)))
            (S.span.CX.comp k (S.dualX.ddual_inv A))
        left_inv := fun k => by
          change S.span.CX.comp (S.span.pLower.map (S.span.actRight.map (S.dualY.ddual_hom B)))
            (S.span.CX.comp
              (S.span.CX.comp (S.span.pLower.map (S.span.actRight.map (S.dualY.ddual_inv B)))
                (S.span.CX.comp k (S.dualX.ddual_hom A)))
              (S.dualX.ddual_inv A)) = k
          rw [S.span.CX.comp_assoc, S.span.CX.comp_assoc k, S.dualX.ddual_hom_inv A, S.span.CX.comp_id,
              ← S.span.CX.comp_assoc, ← S.span.pLower.map_comp, ← S.span.actRight.map_comp,
              S.dualY.ddual_hom_inv B, S.span.actRight.map_id, S.span.pLower.map_id,
              S.span.CX.id_comp]
        right_inv := fun k => by
          let k' : S.span.CX.Hom A (S.span.pLower.obj (S.span.actRight.obj B)) := k
          change S.span.CX.comp (S.span.pLower.map (S.span.actRight.map (S.dualY.ddual_inv B)))
            (S.span.CX.comp
              (S.span.CX.comp (S.span.pLower.map (S.span.actRight.map (S.dualY.ddual_hom B)))
                (S.span.CX.comp k' (S.dualX.ddual_inv A)))
              (S.dualX.ddual_hom A)) = k'
          rw [S.span.CX.comp_assoc, S.span.CX.comp_assoc k', S.dualX.ddual_inv_hom A, S.span.CX.comp_id,
              ← S.span.CX.comp_assoc, ← S.span.pLower.map_comp, ← S.span.actRight.map_comp,
              S.dualY.ddual_inv_hom B, S.span.actRight.map_id, S.span.pLower.map_id,
              S.span.CX.id_comp] }
  nat_left {A₁ A₂ B} g f := by
    let f' : S.span.CY.Hom (S.dualY.obj (S.span.qLower.obj (S.span.actLeft.obj (S.dualX.obj A₂)))) B := f
    change S.span.CX.comp (S.span.pLower.map (S.span.actRight.map (S.dualY.ddual_inv B)))
      (S.span.CX.comp
        (S.span.pAdj.homEquiv (S.dualX.obj (S.dualX.obj A₁)) (S.span.actRight.obj (S.dualY.obj (S.dualY.obj B)))
          (S.transpose (S.dualX.obj A₁) (S.dualY.obj B)
            ((S.span.qAdj.homEquiv (S.dualY.obj B) (S.span.actLeft.obj (S.dualX.obj A₁))).symm
              (S.span.CY.comp (S.dualY.ddual_inv (S.span.qLower.obj (S.span.actLeft.obj (S.dualX.obj A₁))))
                (S.dualY.map (S.span.CY.comp f' (S.dualY.map (S.span.qLower.map (S.span.actLeft.map (S.dualX.map g))))))))))
        (S.dualX.ddual_hom A₁)) =
      S.span.CX.comp
        (S.span.CX.comp (S.span.pLower.map (S.span.actRight.map (S.dualY.ddual_inv B)))
          (S.span.CX.comp
            (S.span.pAdj.homEquiv (S.dualX.obj (S.dualX.obj A₂)) (S.span.actRight.obj (S.dualY.obj (S.dualY.obj B)))
              (S.transpose (S.dualX.obj A₂) (S.dualY.obj B)
                ((S.span.qAdj.homEquiv (S.dualY.obj B) (S.span.actLeft.obj (S.dualX.obj A₂))).symm
                  (S.span.CY.comp (S.dualY.ddual_inv (S.span.qLower.obj (S.span.actLeft.obj (S.dualX.obj A₂))))
                    (S.dualY.map f')))))
            (S.dualX.ddual_hom A₂))) g
    rw [S.dualY.map_comp, ← S.span.CY.comp_assoc,
        dual_ddual_inv_nat S.dualY (S.span.qLower.map (S.span.actLeft.map (S.dualX.map g))),
        S.span.CY.comp_assoc,
        adj_symm_nat_right S.span.qAdj, S.transpose_nat_X, S.span.pAdj.nat_left,
        S.span.CX.comp_assoc, S.dualX.ddual_nat g, ← S.span.CX.comp_assoc,
        ← S.span.CX.comp_assoc, S.span.CX.comp_assoc (S.span.pLower.map (S.span.actRight.map (S.dualY.ddual_inv B)))]
  nat_right {A B₁ B₂} h f := by
    let f' : S.span.CY.Hom (S.dualY.obj (S.span.qLower.obj (S.span.actLeft.obj (S.dualX.obj A)))) B₁ := f
    change S.span.CX.comp (S.span.pLower.map (S.span.actRight.map (S.dualY.ddual_inv B₂)))
      (S.span.CX.comp
        (S.span.pAdj.homEquiv (S.dualX.obj (S.dualX.obj A)) (S.span.actRight.obj (S.dualY.obj (S.dualY.obj B₂)))
          (S.transpose (S.dualX.obj A) (S.dualY.obj B₂)
            ((S.span.qAdj.homEquiv (S.dualY.obj B₂) (S.span.actLeft.obj (S.dualX.obj A))).symm
              (S.span.CY.comp (S.dualY.ddual_inv (S.span.qLower.obj (S.span.actLeft.obj (S.dualX.obj A))))
                (S.dualY.map (S.span.CY.comp h f'))))))
        (S.dualX.ddual_hom A)) =
      S.span.CX.comp (S.span.pLower.map (S.span.actRight.map h))
        (S.span.CX.comp (S.span.pLower.map (S.span.actRight.map (S.dualY.ddual_inv B₁)))
          (S.span.CX.comp
            (S.span.pAdj.homEquiv (S.dualX.obj (S.dualX.obj A)) (S.span.actRight.obj (S.dualY.obj (S.dualY.obj B₁)))
              (S.transpose (S.dualX.obj A) (S.dualY.obj B₁)
                ((S.span.qAdj.homEquiv (S.dualY.obj B₁) (S.span.actLeft.obj (S.dualX.obj A))).symm
                  (S.span.CY.comp (S.dualY.ddual_inv (S.span.qLower.obj (S.span.actLeft.obj (S.dualX.obj A))))
                    (S.dualY.map f')))))
            (S.dualX.ddual_hom A)))
    rw [S.dualY.map_comp, ← S.span.CY.comp_assoc,
        adj_symm_nat_left S.span.qAdj, S.transpose_nat_Y, S.span.pAdj.nat_right,
        ← S.span.CX.comp_assoc, ← S.span.CX.comp_assoc,
        ← S.span.pLower.map_comp, ← S.span.actRight.map_comp,
        dual_ddual_inv_nat S.dualY h,
        S.span.actRight.map_comp, S.span.pLower.map_comp,
        S.span.CX.comp_assoc, S.span.CX.comp_assoc]

private theorem dualizable_equiv_iff (S : DualizableSpan) :
    IsEquiv (phiXY S.span) ↔ IsEquiv (phiYX S.span) := by
  constructor
  · intro hXY
    have hL : IsEquiv (leftAdjXY S) := isEquiv_of_leftAdjoint (leftAdjXY_adj S) hXY
    exact isEquiv_of_dual_conj S.dualY S.dualX (phiYX S.span) hL
  · intro hYX
    have hL' : IsEquiv (leftAdjYX S) := isEquiv_of_leftAdjoint (leftAdjYX_adj S) hYX
    exact isEquiv_of_dual_conj S.dualX S.dualY (phiXY S.span) hL'

/-! ## Part 5: Positive Witness (`fin2SwapSpan`) & Negative Witness (`asymmetricSpan`) -/

private def fin2Swap_sq_iso :
    NatIso (CatFunctor.id (fiberRelCat Bool))
      (CatFunctor.comp (phiXY fin2SwapSpan.span) (phiXY fin2SwapSpan.span)) where
  hom A b :=
    match b with
    | false => fun x y => y = Sum.inr (Sum.inl x)
    | true => fun x y => y = Sum.inl (Sum.inr x)
  inv A b :=
    match b with
    | false => fun y x => y = Sum.inr (Sum.inl x)
    | true => fun y x => y = Sum.inl (Sum.inr x)
  hom_inv A := by
    funext b y₁ y₂
    cases b
    · dsimp [fiberRelCat, phiXY, CatFunctor.comp, fin2SwapSpan, fin2QLower, fin2ActLeft]
      cases y₁ with
      | inl e => exact Empty.elim e
      | inr y₁' =>
        cases y₁' with
        | inl x₁ =>
          cases y₂ with
          | inl e => exact Empty.elim e
          | inr y₂' =>
            cases y₂' with
            | inl x₂ =>
              exact propext
                ⟨fun ⟨x, h1, h2⟩ => h1.trans h2.symm,
                 fun h => ⟨x₁, rfl, h.symm⟩⟩
            | inr e => exact Empty.elim e
        | inr e => exact Empty.elim e
    · dsimp [fiberRelCat, phiXY, CatFunctor.comp, fin2SwapSpan, fin2QLower, fin2ActLeft]
      cases y₁ with
      | inl y₁' =>
        cases y₁' with
        | inl e => exact Empty.elim e
        | inr x₁ =>
          cases y₂ with
          | inl y₂' =>
            cases y₂' with
            | inl e => exact Empty.elim e
            | inr x₂ =>
              exact propext
                ⟨fun ⟨x, h1, h2⟩ => h1.trans h2.symm,
                 fun h => ⟨x₁, rfl, h.symm⟩⟩
          | inr e => exact Empty.elim e
      | inr e => exact Empty.elim e
  inv_hom A := by
    funext b x₁ x₂
    cases b
    · exact propext
        ⟨fun ⟨y, h1, h2⟩ => Sum.inl.inj (Sum.inr.inj (h1.symm.trans h2)),
         fun h => ⟨Sum.inr (Sum.inl x₁), rfl, congrArg Sum.inr (congrArg Sum.inl h)⟩⟩
    · exact propext
        ⟨fun ⟨y, h1, h2⟩ => Sum.inr.inj (Sum.inl.inj (h1.symm.trans h2)),
         fun h => ⟨Sum.inl (Sum.inr x₁), rfl, congrArg Sum.inl (congrArg Sum.inr h)⟩⟩
  naturality {A B} R := by
    funext b x z
    cases b
    · dsimp [fiberRelCat, phiXY, CatFunctor.comp, CatFunctor.id, fin2SwapSpan, fin2QLower, fin2ActLeft]
      cases z with
      | inl e => exact Empty.elim e
      | inr z' =>
        cases z' with
        | inl z'' =>
          exact propext
            ⟨fun ⟨y, h1, h2⟩ => ⟨z'', by subst h1; exact h2, rfl⟩,
             fun ⟨y, h1, h2⟩ => ⟨Sum.inr (Sum.inl x), rfl, by
               have hy : y = z'' := Sum.inl.inj (Sum.inr.inj h2.symm)
               exact hy ▸ h1⟩⟩
        | inr e => exact Empty.elim e
    · dsimp [fiberRelCat, phiXY, CatFunctor.comp, CatFunctor.id, fin2SwapSpan, fin2QLower, fin2ActLeft]
      cases z with
      | inl z' =>
        cases z' with
        | inl e => exact Empty.elim e
        | inr z'' =>
          exact propext
            ⟨fun ⟨y, h1, h2⟩ => ⟨z'', by subst h1; exact h2, rfl⟩,
             fun ⟨y, h1, h2⟩ => ⟨Sum.inl (Sum.inr x), rfl, by
               have hy : y = z'' := Sum.inr.inj (Sum.inl.inj h2.symm)
               exact hy ▸ h1⟩⟩
      | inr e => exact Empty.elim e

private theorem fin2Swap_phiXY_equiv : IsEquiv (phiXY fin2SwapSpan.span) :=
  ⟨phiXY fin2SwapSpan.span, ⟨fin2Swap_sq_iso⟩, ⟨natIso_symm fin2Swap_sq_iso⟩⟩

private theorem fin2Swap_nontrivial :
    (phiXY fin2SwapSpan.span).obj fin2Obj10 ≠ fin2Obj10 := by
  intro h
  have hfalse := congrFun h false
  dsimp [phiXY, CatFunctor.comp, fin2SwapSpan, fin2QLower, fin2ActLeft, fin2Obj10] at hfalse
  cases hfalse

private theorem asymmetric_phiXY_equiv : IsEquiv (phiXY asymmetricSpan) :=
  ⟨CatFunctor.id natLeCat,
   ⟨natIso_id (CatFunctor.id natLeCat)⟩,
   ⟨natIso_id (CatFunctor.id natLeCat)⟩⟩

private theorem asymmetric_phiYX_not_equiv : ¬ IsEquiv (phiYX asymmetricSpan) := by
  rintro ⟨G, _, ⟨ε⟩⟩
  have hle : (1 : Nat) ≤ 0 := (ε.inv (1 : Nat)).down
  exact Nat.not_succ_le_zero 0 hle

end OMA.P_mo_351434

theorem OMA.solution : type_of% @OMA.S_mo_351434.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S
    exact ⟨⟨OMA.P_mo_351434.leftAdjXY_adj S⟩,
           ⟨OMA.P_mo_351434.leftAdjYX_adj S⟩,
           OMA.P_mo_351434.dualizable_equiv_iff S⟩
  · intro C D R L₁ L₂ a₁ a₂
    exact ⟨OMA.P_mo_351434.leftAdjoint_unique R L₁ L₂ a₁ a₂⟩
  · exact ⟨OMA.P_mo_351434.fin2Swap_phiXY_equiv,
           (OMA.P_mo_351434.dualizable_equiv_iff OMA.S_mo_351434.fin2SwapSpan).mp
             OMA.P_mo_351434.fin2Swap_phiXY_equiv,
           OMA.P_mo_351434.fin2Swap_nontrivial⟩
  · exact ⟨OMA.P_mo_351434.asymmetric_phiXY_equiv,
           OMA.P_mo_351434.asymmetric_phiYX_not_equiv⟩
