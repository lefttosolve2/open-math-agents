import OMAStatements.S_mo_365271
import Mathlib

namespace OMA.S_mo_365271.Proof

open CategoryTheory Opposite Limits

private lemma exists_iso_coyoneda_of_preservesColimits
    {C : Type} [SmallCategory C] [IsIdempotentComplete C]
    (Q : C ⥤ Type)
    [PreservesColimitsOfSize.{0, 0} (coyoneda.obj (op Q))] :
    ∃ (c : C), Nonempty (Q ≅ coyoneda.obj (op c)) := by
  let I : Type := Σ c : C, Q.obj c
  let G : I → (C ⥤ Type) := fun i => coyoneda.obj (op i.1)
  let π : (∐ G) ⟶ Q := Limits.Sigma.desc fun i => coyonedaEquiv.symm i.2
  have hπ_app : ∀ c : C, Epi (π.app c) := by
    intro c
    rw [epi_iff_surjective]
    intro x
    refine ⟨((Limits.Sigma.ι G ⟨c, x⟩).app c) (𝟙 c), ?_⟩
    have h0 : (Limits.Sigma.ι G ⟨c, x⟩ ≫ π).app c = (coyonedaEquiv.symm x).app c :=
      NatTrans.congr_app (Limits.Sigma.ι_desc (fun i : I => coyonedaEquiv.symm i.2) ⟨c, x⟩) c
    have h1 := ConcreteCategory.congr_hom h0 (𝟙 c)
    change (π.app c) (((Limits.Sigma.ι G ⟨c, x⟩).app c) (𝟙 c)) = Q.map (𝟙 c) x at h1
    simpa using h1
  have _ : Epi π := NatTrans.epi_of_epi_app π
  let H : (C ⥤ Type) ⥤ Type := coyoneda.obj (op Q)
  have hH_epi : Epi (H.map π) := inferInstance
  obtain ⟨u, hu⟩ : ∃ u : H.obj (∐ G), H.map π u = 𝟙 Q :=
    (epi_iff_surjective (H.map π)).mp hH_epi (𝟙 Q)
  have hu_eq : u ≫ π = 𝟙 Q := hu
  let eSigma : H.obj (∐ G) ≅ (Σ i : I, H.obj (G i)) :=
    PreservesCoproduct.iso H G ≪≫ Types.coproductIso (fun i => H.obj (G i))
  let pre := eSigma.hom u
  let i₀ : I := pre.1
  let s : Q ⟶ coyoneda.obj (op i₀.1) := pre.2
  have hs_eq : s ≫ Limits.Sigma.ι G i₀ = u := by
    have h1 : eSigma.inv pre = u := by
      have := ConcreteCategory.congr_hom eSigma.hom_inv_id u
      simp [pre] at this ⊢
    have h2 : eSigma.inv ⟨i₀, s⟩ = H.map (Limits.Sigma.ι G i₀) s := by
      have hfac_mor : (TypeCat.ofHom fun x : H.obj (G i₀) => (⟨i₀, x⟩ : Σ i : I, H.obj (G i))) ≫
          eSigma.inv = H.map (Limits.Sigma.ι G i₀) := by
        dsimp [eSigma]
        rw [← Category.assoc]
        erw [Types.coproductIso_mk_comp_inv (fun i => H.obj (G i)) i₀]
        simp [sigmaComparison]
      have hfac := ConcreteCategory.congr_hom hfac_mor s
      exact hfac
    exact h2.symm.trans h1
  let r : coyoneda.obj (op i₀.1) ⟶ Q := coyonedaEquiv.symm i₀.2
  have hsr : s ≫ r = 𝟙 Q := by
    calc s ≫ r
        = s ≫ Limits.Sigma.ι G i₀ ≫ π := by simp [π, r]
      _ = (s ≫ Limits.Sigma.ι G i₀) ≫ π := by rw [Category.assoc]
      _ = u ≫ π := by rw [hs_eq]
      _ = 𝟙 Q := hu_eq
  let e : i₀.1 ⟶ i₀.1 := (Coyoneda.fullyFaithful.preimage (r ≫ s)).unop
  have he_map : coyoneda.map e.op = r ≫ s := by
    dsimp [e]
    exact Coyoneda.fullyFaithful.map_preimage (r ≫ s)
  have he_idem : e ≫ e = e := by
    have hop : e.op ≫ e.op = e.op := by
      apply Coyoneda.fullyFaithful.map_injective
      rw [Functor.map_comp, he_map, Category.assoc, ← Category.assoc s r s, hsr, Category.id_comp]
    exact Quiver.Hom.op_inj hop
  obtain ⟨c₁, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split i₀.1 e he_idem
  refine ⟨c₁, ⟨{
    hom := s ≫ coyoneda.map i.op
    inv := coyoneda.map p.op ≫ r
    hom_inv_id := by
      calc s ≫ coyoneda.map i.op ≫ coyoneda.map p.op ≫ r
          = s ≫ (coyoneda.map i.op ≫ coyoneda.map p.op) ≫ r := by simp [Category.assoc]
        _ = s ≫ coyoneda.map (p ≫ i).op ≫ r := by rw [← Functor.map_comp]; rfl
        _ = s ≫ coyoneda.map e.op ≫ r := by rw [hpi]
        _ = s ≫ (r ≫ s) ≫ r := by rw [he_map]
        _ = (s ≫ r) ≫ (s ≫ r) := by simp [Category.assoc]
        _ = 𝟙 Q := by rw [hsr, Category.id_comp]
    inv_hom_id := by
      calc coyoneda.map p.op ≫ r ≫ s ≫ coyoneda.map i.op
          = coyoneda.map p.op ≫ (r ≫ s) ≫ coyoneda.map i.op := by simp [Category.assoc]
        _ = coyoneda.map p.op ≫ coyoneda.map e.op ≫ coyoneda.map i.op := by rw [he_map]
        _ = coyoneda.map (i ≫ e ≫ p).op := by
            rw [← Functor.map_comp, ← Functor.map_comp]
            simp [op_comp, Category.assoc]
        _ = coyoneda.map (𝟙 c₁).op := by
            have hiep : i ≫ e ≫ p = 𝟙 c₁ := by
              rw [← hpi, ← Category.assoc, ← Category.assoc, hip, Category.id_comp, hip]
            rw [hiep]
        _ = 𝟙 (coyoneda.obj (op c₁)) := by simp
  }⟩⟩

private lemma part1
    (C D : Type) [SmallCategory C] [SmallCategory D] [IsIdempotentComplete C]
    (F : (C ⥤ Type) ⥤ (D ⥤ Type)) :
    (∃ (f : D ⥤ C), Nonempty (F ≅ (Functor.whiskeringLeft D C Type).obj f)) ↔
      (F.IsLeftAdjoint ∧ F.IsRightAdjoint) := by
  constructor
  · rintro ⟨f, ⟨e⟩⟩
    have adjL : f.lan ⊣ (Functor.whiskeringLeft D C Type).obj f := f.lanAdjunction Type
    have adjR : (Functor.whiskeringLeft D C Type).obj f ⊣ f.ran := f.ranAdjunction Type
    exact ⟨(adjR.ofNatIsoLeft e.symm).isLeftAdjoint, (adjL.ofNatIsoRight e.symm).isRightAdjoint⟩
  · rintro ⟨hL, hR⟩
    let L : (D ⥤ Type) ⥤ (C ⥤ Type) := F.leftAdjoint
    let adjL : L ⊣ F := Adjunction.ofIsRightAdjoint F
    have hrep : ∀ d : D, ∃ c : C, Nonempty (L.obj (coyoneda.obj (op d)) ≅ coyoneda.obj (op c)) := by
      intro d
      let eH : coyoneda.obj (op (L.obj (coyoneda.obj (op d)))) ≅
          F ⋙ (evaluation D Type).obj d :=
        NatIso.ofComponents
          (fun X => ((adjL.homEquiv (coyoneda.obj (op d)) X).trans coyonedaEquiv).toIso)
          (fun {X Y} φ => by
            ext α
            change ((adjL.homEquiv (coyoneda.obj (op d)) Y (α ≫ φ)).app d) (𝟙 d) =
              ((F.map φ).app d) (((adjL.homEquiv (coyoneda.obj (op d)) X α).app d) (𝟙 d))
            rw [Adjunction.homEquiv_naturality_right]
            rfl)
      have _ : PreservesColimitsOfSize.{0, 0} (F ⋙ (evaluation D Type).obj d) := inferInstance
      have _ : PreservesColimitsOfSize.{0, 0} (coyoneda.obj (op (L.obj (coyoneda.obj (op d))))) :=
        preservesColimits_of_natIso eH.symm
      exact exists_iso_coyoneda_of_preservesColimits (L.obj (coyoneda.obj (op d)))
    choose cobj hiso using hrep
    let eObj : ∀ d : D, L.obj (coyoneda.obj (op d)) ≅ coyoneda.obj (op (cobj d)) :=
      fun d => (hiso d).some
    let f : D ⥤ C :=
      { obj := cobj
        map := fun {d₁ d₂} g =>
          (Coyoneda.fullyFaithful.preimage
            ((eObj d₂).inv ≫ L.map (coyoneda.map g.op) ≫ (eObj d₁).hom)).unop
        map_id := fun d => by
          apply Quiver.Hom.op_inj
          apply Coyoneda.fullyFaithful.map_injective
          simp
        map_comp := fun {d₁ d₂ d₃} g₁ g₂ => by
          apply Quiver.Hom.op_inj
          apply Coyoneda.fullyFaithful.map_injective
          simp only [op_comp, Functor.map_comp, Quiver.Hom.op_unop,
            Coyoneda.fullyFaithful.map_preimage, Category.assoc, Iso.hom_inv_id_assoc] }
    have hf_nat : ∀ {d₁ d₂ : D} (g : d₁ ⟶ d₂),
        coyoneda.map (f.map g).op = (eObj d₂).inv ≫ L.map (coyoneda.map g.op) ≫ (eObj d₁).hom := by
      intro d₁ d₂ g
      exact Coyoneda.fullyFaithful.map_preimage _
    refine ⟨f, ⟨NatIso.ofComponents (fun X => NatIso.ofComponents (fun d =>
      ((coyonedaEquiv.symm.trans (adjL.homEquiv (coyoneda.obj (op d)) X).symm).trans
        (Iso.homCongr (eObj d) (Iso.refl X))).trans coyonedaEquiv |>.toIso)
      (fun {d₁ d₂} g => by
        ext x
        change (((eObj d₂).inv ≫ (adjL.homEquiv (coyoneda.obj (op d₂)) X).symm
          (coyonedaEquiv.symm ((F.obj X).map g x))).app (f.obj d₂)) (𝟙 (f.obj d₂)) =
          X.map (f.map g) ((((eObj d₁).inv ≫ (adjL.homEquiv (coyoneda.obj (op d₁)) X).symm
            (coyonedaEquiv.symm x)).app (f.obj d₁)) (𝟙 (f.obj d₁)))
        have hnat1 : coyonedaEquiv.symm ((F.obj X).map g x) =
            coyoneda.map g.op ≫ coyonedaEquiv.symm x := by
          ext d' h
          simp [coyonedaEquiv]
        have hnat2 : (adjL.homEquiv (coyoneda.obj (op d₂)) X).symm
            (coyoneda.map g.op ≫ coyonedaEquiv.symm x) =
            L.map (coyoneda.map g.op) ≫ (adjL.homEquiv (coyoneda.obj (op d₁)) X).symm
              (coyonedaEquiv.symm x) := by
          rw [Adjunction.homEquiv_naturality_left_symm]
        rw [hnat1, hnat2]
        have h3 : (eObj d₂).inv ≫ L.map (coyoneda.map g.op) ≫
            (adjL.homEquiv (coyoneda.obj (op d₁)) X).symm (coyonedaEquiv.symm x) =
            coyoneda.map (f.map g).op ≫ (eObj d₁).inv ≫
              (adjL.homEquiv (coyoneda.obj (op d₁)) X).symm (coyonedaEquiv.symm x) := by
          rw [hf_nat g]
          simp [Category.assoc]
        have h4 := ConcreteCategory.congr_hom
          (congrArg (fun α : coyoneda.obj (op (f.obj d₂)) ⟶ X => α.app (f.obj d₂)) h3)
          (𝟙 (f.obj d₂))
        have h5 := ConcreteCategory.congr_hom
          (((eObj d₁).inv ≫ (adjL.homEquiv (coyoneda.obj (op d₁)) X).symm
            (coyonedaEquiv.symm x)).naturality (f.map g)) (𝟙 (f.obj d₁))
        dsimp at h4 h5 ⊢
        rw [h4]
        rw [Category.id_comp] at h5
        simpa using h5))
      (fun {X Y} φ => by
        ext d x
        change (((eObj d).inv ≫ (adjL.homEquiv (coyoneda.obj (op d)) Y).symm
          (coyonedaEquiv.symm ((F.map φ).app d x))).app (f.obj d)) (𝟙 (f.obj d)) =
          φ.app (f.obj d) ((((eObj d).inv ≫ (adjL.homEquiv (coyoneda.obj (op d)) X).symm
            (coyonedaEquiv.symm x)).app (f.obj d)) (𝟙 (f.obj d)))
        have h1 : coyonedaEquiv.symm ((F.map φ).app d x) =
            coyonedaEquiv.symm x ≫ F.map φ := by
          ext d' h
          simp [coyonedaEquiv]
        rw [h1, Adjunction.homEquiv_naturality_right_symm]
        simp)⟩⟩

private inductive IdemMon : Type
  | one
  | idem
  deriving DecidableEq

private def idemMul : IdemMon → IdemMon → IdemMon
  | .one, x => x
  | x, .one => x
  | .idem, .idem => .idem

private instance : Monoid IdemMon where
  mul := idemMul
  one := .one
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl

private abbrev CEx : Type := SingleObj IdemMon
private abbrev DEx : Type := Discrete PUnit

private abbrev idemHom : SingleObj.star IdemMon ⟶ SingleObj.star IdemMon := IdemMon.idem

private lemma idemHom_comp : idemHom ≫ idemHom = idemHom := rfl

private def constFunc : (DEx ⥤ Type) ⥤ (CEx ⥤ Type) where
  obj Y :=
    { obj := fun _ => Y.obj ⟨PUnit.unit⟩
      map := fun _ => 𝟙 (Y.obj ⟨PUnit.unit⟩)
      map_id := fun _ => rfl
      map_comp := fun _ _ => (Category.comp_id _).symm }
  map φ :=
    { app := fun _ => φ.app ⟨PUnit.unit⟩
      naturality := fun _ => by simp }
  map_id _ := rfl
  map_comp _ _ := rfl

private def fixFunc : (CEx ⥤ Type) ⥤ (DEx ⥤ Type) where
  obj X :=
    { obj := fun _ => {x : X.obj (SingleObj.star IdemMon) // X.map idemHom x = x}
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => (Category.comp_id _).symm }
  map {X Y} φ :=
    { app := fun _ => TypeCat.ofHom fun x => ⟨φ.app (SingleObj.star IdemMon) x.1, by
        have h := ConcreteCategory.congr_hom (φ.naturality idemHom) x.1
        change φ.app (SingleObj.star IdemMon) (X.map idemHom x.1) =
          Y.map idemHom (φ.app (SingleObj.star IdemMon) x.1) at h
        rw [← h, x.2]⟩
      naturality := fun _ => by simp }
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma fixFunc_isRightAdjoint : fixFunc.IsRightAdjoint := by
  let adj : constFunc ⊣ fixFunc := Adjunction.mkOfHomEquiv
    { homEquiv := fun Y X =>
        { toFun := fun α =>
            { app := fun _ => TypeCat.ofHom fun y => ⟨α.app (SingleObj.star IdemMon) y, by
                have h := ConcreteCategory.congr_hom (α.naturality idemHom) y
                change α.app (SingleObj.star IdemMon) y =
                  X.map idemHom (α.app (SingleObj.star IdemMon) y) at h
                exact h.symm⟩
              naturality := fun {a b} f => by
                rcases a with ⟨⟨⟩⟩
                rcases b with ⟨⟨⟩⟩
                have hf : f = 𝟙 _ := Subsingleton.elim _ _
                subst hf
                simp }
          invFun := fun β =>
            { app := fun _ => TypeCat.ofHom fun y => (β.app ⟨PUnit.unit⟩ y).1
              naturality := fun {a b} m => by
                cases a; cases b
                ext y
                change IdemMon at m
                cases m with
                | one =>
                  change (β.app ⟨PUnit.unit⟩ y).1 =
                    X.map (𝟙 (SingleObj.star IdemMon)) (β.app ⟨PUnit.unit⟩ y).1
                  simp
                | idem =>
                  exact (β.app ⟨PUnit.unit⟩ y).2.symm }
          left_inv := fun α => by
            ext a y
            cases a
            rfl
          right_inv := fun β => by
            ext a y
            rcases a with ⟨⟨⟩⟩
            rfl }
      homEquiv_naturality_left_symm := fun f β => by
        ext a y
        cases a
        rfl
      homEquiv_naturality_right := fun α g => by
        ext a y
        rcases a with ⟨⟨⟩⟩
        rfl }
  exact adj.isRightAdjoint

private lemma fixFunc_isLeftAdjoint : fixFunc.IsLeftAdjoint := by
  let adj : fixFunc ⊣ constFunc := Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun α =>
            { app := fun _ => TypeCat.ofHom fun x => α.app ⟨PUnit.unit⟩
                ⟨X.map idemHom x, by
                  have h := ConcreteCategory.congr_hom (X.map_comp idemHom idemHom) x
                  rw [idemHom_comp] at h
                  exact h.symm⟩
              naturality := fun {a b} m => by
                cases a; cases b
                ext x
                change IdemMon at m
                cases m with
                | one =>
                  change α.app ⟨PUnit.unit⟩ ⟨X.map idemHom (X.map (𝟙 _) x), _⟩ =
                    α.app ⟨PUnit.unit⟩ ⟨X.map idemHom x, _⟩
                  simp
                | idem =>
                  change α.app ⟨PUnit.unit⟩ ⟨X.map idemHom (X.map idemHom x), _⟩ =
                    α.app ⟨PUnit.unit⟩ ⟨X.map idemHom x, _⟩
                  congr 1
                  apply Subtype.ext
                  have h := ConcreteCategory.congr_hom (X.map_comp idemHom idemHom) x
                  rw [idemHom_comp] at h
                  exact h.symm }
          invFun := fun β =>
            { app := fun _ => TypeCat.ofHom fun x => β.app (SingleObj.star IdemMon) x.1
              naturality := fun {a b} f => by
                rcases a with ⟨⟨⟩⟩
                rcases b with ⟨⟨⟩⟩
                have hf : f = 𝟙 _ := Subsingleton.elim _ _
                subst hf
                simp }
          left_inv := fun α => by
            ext a x
            rcases a with ⟨⟨⟩⟩
            change α.app ⟨PUnit.unit⟩ ⟨X.map idemHom x.1, _⟩ = α.app ⟨PUnit.unit⟩ x
            congr 1
            exact Subtype.ext x.2
          right_inv := fun β => by
            ext a x
            cases a
            have h := ConcreteCategory.congr_hom (β.naturality idemHom) x
            change β.app (SingleObj.star IdemMon) (X.map idemHom x) =
              β.app (SingleObj.star IdemMon) x at h
            exact h }
      homEquiv_naturality_left_symm := fun {X₁ X₂ Y} f β => by
        ext a x
        rcases a with ⟨⟨⟩⟩
        rfl
      homEquiv_naturality_right := fun {X Y₁ Y₂} α g => by
        ext a x
        cases a
        rfl }
  exact adj.isLeftAdjoint

private lemma part2 :
    ∃ (C D : Type) (_ : SmallCategory C) (_ : SmallCategory D)
      (F : (C ⥤ Type) ⥤ (D ⥤ Type)),
      F.IsLeftAdjoint ∧ F.IsRightAdjoint ∧
      ∀ (f : D ⥤ C), IsEmpty (F ≅ (Functor.whiskeringLeft D C Type).obj f) := by
  refine ⟨CEx, DEx, inferInstance, inferInstance, fixFunc,
    fixFunc_isLeftAdjoint, fixFunc_isRightAdjoint, fun f => ⟨fun e => ?_⟩⟩
  let X : CEx ⥤ Type := coyoneda.obj (op (SingleObj.star IdemMon))
  let isoSet : ((fixFunc.obj X).obj ⟨PUnit.unit⟩) ≅ (X.obj (f.obj ⟨PUnit.unit⟩)) :=
    (e.app X).app ⟨PUnit.unit⟩
  have hstar : f.obj ⟨PUnit.unit⟩ = SingleObj.star IdemMon := rfl
  let eqv : ((fixFunc.obj X).obj ⟨PUnit.unit⟩) ≃ IdemMon :=
    isoSet.toEquiv.trans (Equiv.cast (congrArg X.obj hstar))
  have hsub : Subsingleton ((fixFunc.obj X).obj ⟨PUnit.unit⟩) := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    change idemMul IdemMon.idem a = a at ha
    change idemMul IdemMon.idem b = b at hb
    cases a <;> cases b <;> simp [idemMul] at ha hb ⊢
  have h1 : eqv.symm .one = eqv.symm .idem := Subsingleton.elim _ _
  have h2 : IdemMon.one = IdemMon.idem := eqv.symm.injective h1
  exact IdemMon.noConfusion h2

end OMA.S_mo_365271.Proof

theorem OMA.solution : type_of% @OMA.S_mo_365271.main :=
  ⟨OMA.S_mo_365271.Proof.part1, OMA.S_mo_365271.Proof.part2⟩
