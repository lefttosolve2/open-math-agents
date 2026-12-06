import OMAStatements.S_mo_218328

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Topology Opposite
open OMA.S_mo_218328
open scoped Classical

noncomputable section

namespace OMA.P_mo_218328

abbrev A := AddCommGrpCat.{0}
abbrev X := TopCat.of (WithUpperSet (Fin 3))
abbrev Z := TopCat.of (WithUpperSet (Fin 2))

private def incFun (z : WithUpperSet (Fin 2)) : WithUpperSet (Fin 3) :=
  ⟨z.val, by omega⟩

private def retFun (x : WithUpperSet (Fin 3)) : WithUpperSet (Fin 2) :=
  ⟨min x.val 1, by omega⟩

private def i : Z ⟶ X := TopCat.ofHom ⟨incFun, by
  apply Topology.IsUpperSet.monotone_iff_continuous.mp
  intro a b h
  exact h⟩

private def r : X ⟶ Z := TopCat.ofHom ⟨retFun, by
  apply Topology.IsUpperSet.monotone_iff_continuous.mp
  intro a b h
  change min a.val 1 ≤ min b.val 1
  exact min_le_min (show a.val ≤ b.val from h) le_rfl⟩

private theorem ri (z : Z) : r (i z) = z := by
  apply Fin.ext
  change min z.val 1 = z.val
  omega

private theorem ir_le (x : X) : i (r x) ≤ x := by
  change min x.val 1 ≤ x.val
  exact min_le_left _ _

private theorem inc_le {z w : Z} (h : i z ≤ i w) : z ≤ w := h

private theorem i_closed : IsClosedEmbedding i := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap i.hom.continuous (fun a b h => ?_) ?_
  · exact (ri a).symm.trans ((congrArg r h).trans (ri b))
  · intro C hC
    rw [Topology.IsUpperSet.isClosed_iff_isLower] at hC ⊢
    rintro _ x hxy ⟨z, hz, rfl⟩
    have hx : x.val < 2 := by
      change x.val ≤ z.val at hxy
      omega
    let z' : Z := ⟨x.val, hx⟩
    have heq : i z' = x := Fin.ext rfl
    exact ⟨z', hC (inc_le (show i z' ≤ i z from heq.symm ▸ hxy)) hz, heq⟩

private theorem retInc_open_le (U : Opens X) : (Opens.map r).obj ((Opens.map i).obj U) ≤ U := by
  intro x hx
  exact (Topology.IsUpperSet.isOpen_iff_isUpperSet.mp U.isOpen) (ir_le x) hx

private theorem incRet_open_le (U : Opens Z) : U ≤ (Opens.map i).obj ((Opens.map r).obj U) := by
  intro z hz
  change retFun (incFun z) ∈ U
  rw [show retFun (incFun z) = z from ri z]
  exact hz

private def retAdj : TopCat.Sheaf.pushforward A r ⊣ TopCat.Sheaf.pushforward A i :=
  Adjunction.mkOfUnitCounit {
    unit := {
      app := fun F => ⟨{
        app := fun U => F.obj.map (homOfLE (retInc_open_le U.unop)).op
        naturality := by
          intro U V e
          change F.obj.map e ≫ F.obj.map (homOfLE (retInc_open_le V.unop)).op =
            F.obj.map (homOfLE (retInc_open_le U.unop)).op ≫
              F.obj.map ((Opens.map r).op.map ((Opens.map i).op.map e))
          rw [← F.obj.map_comp, ← F.obj.map_comp]
          congr 1 }⟩
      naturality := by
        intro F G f
        apply CategoryTheory.Sheaf.hom_ext
        ext1
        funext U
        exact (f.hom.naturality _).symm }
    counit := {
      app := fun F => ⟨{
        app := fun U => F.obj.map (homOfLE (incRet_open_le U.unop)).op
        naturality := by
          intro U V e
          change F.obj.map ((Opens.map i).op.map ((Opens.map r).op.map e)) ≫
            F.obj.map (homOfLE (incRet_open_le V.unop)).op =
              F.obj.map (homOfLE (incRet_open_le U.unop)).op ≫ F.obj.map e
          rw [← F.obj.map_comp, ← F.obj.map_comp]
          congr 1 }⟩
      naturality := by
        intro F G f
        apply CategoryTheory.Sheaf.hom_ext
        ext1
        funext U
        exact (f.hom.naturality _).symm }
    left_triangle := by
      ext F
      apply CategoryTheory.Sheaf.hom_ext
      ext1
      funext U
      change F.obj.map _ ≫ F.obj.map _ = 𝟙 _
      rw [← F.obj.map_comp]
      exact (congrArg F.obj.map (Subsingleton.elim _ (𝟙 _))).trans (F.obj.map_id _)
    right_triangle := by
      ext F
      apply CategoryTheory.Sheaf.hom_ext
      ext1
      funext U
      change F.obj.map _ ≫ F.obj.map _ = 𝟙 _
      rw [← F.obj.map_comp]
      exact (congrArg F.obj.map (Subsingleton.elim _ (𝟙 _))).trans (F.obj.map_id _) }

private def retIso : TopCat.Sheaf.pullback A i ≅ TopCat.Sheaf.pushforward A r :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction A i).leftAdjointUniq retAdj

private abbrev grp := ZMod 2
private def V : A := AddCommGrpCat.of grp
private def W : A := AddCommGrpCat.of (grp × grp)

private def first : W ⟶ V := AddCommGrpCat.ofHom (AddMonoidHom.fst grp grp)
private def second : W ⟶ V := AddCommGrpCat.ofHom (AddMonoidHom.snd grp grp)
private def left : V ⟶ W := AddCommGrpCat.ofHom (AddMonoidHom.inl grp grp)
private def right : V ⟶ W := AddCommGrpCat.ofHom (AddMonoidHom.inr grp grp)

private def y : X := ⟨2, by decide⟩
private def x : X := ⟨1, by decide⟩
private def z : Z := ⟨1, by decide⟩

private def openOnly : Opens X := Alexandrov.principalOpen y

private abbrev sky {Y : TopCat.{0}} (p : Y) (B : A) : Y.Sheaf A := skyscraperSheaf p B

private def skyIso {Y : TopCat.{0}} {p : Y} {B : A} {U : Opens Y} (hp : p ∈ U) :
    (sky p B).obj.obj (op U) ≅ B := eqToIso (if_pos hp)

private theorem skyZero {Y : TopCat.{0}} {p : Y} {B : A} {U : Opens Y} (hp : p ∉ U) :
    IsZero ((sky p B).obj.obj (op U)) := by
  change IsZero (if p ∈ U then B else terminal A)
  rw [if_neg hp]
  exact (isZero_zero A).of_iso (terminalIsTerminal.uniqueUpToIso (isZero_zero A).isTerminal)

private abbrev push := TopCat.Sheaf.pushforward A r
private abbrev pushI := TopCat.Sheaf.pushforward A i

private abbrev zSky : A ⥤ Z.Sheaf A := skyscraperSheafFunctor z

private instance : zSky.Additive := zSky.additive_of_preserves_binary_products

private abbrev zMap {B C : A} (f : B ⟶ C) : zSky.obj B ⟶ zSky.obj C := zSky.map f

private abbrev closedTerm : X.Sheaf A := pushI.obj (zSky.obj V)

private def pushSkyW : push.obj (sky y W) ≅ zSky.obj W := Iso.refl _

private def sourceDifferential : sky y W ⟶ closedTerm :=
  (retAdj.homEquiv (sky y W) (zSky.obj V)) (pushSkyW.hom ≫ zMap second)

private theorem shape01 : (ComplexShape.up ℤ).Rel 0 1 := by decide

private abbrev F : SheafComplex X := HomologicalComplex.double sourceDifferential shape01
private abbrev G : SheafComplex Z := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (zSky.obj V)

private theorem shapeMinus : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
private theorem shape12 : (ComplexShape.up ℤ).Rel 1 2 := by decide

open HomologicalComplex in
private def splitEquiv {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    {K : CochainComplex C ℤ} {A₀ : C} (hk : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → IsZero (K.X n))
    (p : K.X 0 ⟶ A₀) (j : A₀ ⟶ K.X 0) (s : K.X 1 ⟶ K.X 0)
    (hp : j ≫ p = 𝟙 A₀) (hj : j ≫ K.d 0 1 = 0)
    (h0 : p ≫ j + K.d 0 1 ≫ s = 𝟙 (K.X 0))
    (h1 : s ≫ K.d 0 1 = 𝟙 (K.X 1)) :
    HomotopyEquiv K ((single C (ComplexShape.up ℤ) 0).obj A₀) := by
  let u := mkHomToSingle p (fun n hn => by
    have h : n = -1 := by change n + 1 = 0 at hn; omega
    subst n
    exact (hk (-1) (by decide) (by decide)).eq_of_src _ _)
  let v := mkHomFromSingle j (fun n hn => by
    have h : n = 1 := by change (0 : ℤ) + 1 = n at hn; omega
    subst n
    exact hj)
  let t (a b : ℤ) : K.X a ⟶ K.X b :=
    if h : a = 1 ∧ b = 0 then eqToHom (congrArg K.X h.1) ≫ s ≫ eqToHom (congrArg K.X h.2.symm) else 0
  have ht0 : t 1 0 = s := by simp [t]
  have ht1 : t 0 (-1) = 0 := by simp [t]
  have ht2 : t 2 1 = 0 := by simp [t]
  have ht : Homotopy (𝟙 K) (u ≫ v) := by
    refine ⟨t, ?_, ?_⟩
    · intro a b h
      dsimp only [t]
      split_ifs with e
      · exact (h (e.2.symm ▸ e.1.symm ▸ shape01)).elim
      · rfl
    · intro n
      by_cases hn0 : n = 0
      · subst n
        rw [dNext_eq _ shape01, prevD_eq _ shapeMinus, ht0, ht1]
        simpa [u, v, Category.assoc, add_comm] using h0.symm
      · by_cases hn1 : n = 1
        · subst n
          rw [dNext_eq _ shape12, prevD_eq _ shape01, ht2, ht0]
          have hu : u.f 1 = 0 :=
            (isZero_single_obj_X (ComplexShape.up ℤ) 0 A₀ 1 (by decide)).eq_of_tgt _ _
          simpa [hu] using h1.symm
        · exact (hk n hn0 hn1).eq_of_src _ _
  refine ⟨u, v, ht.symm, Homotopy.ofEq ?_⟩
  apply from_single_hom_ext
  simp [u, v, Category.assoc, reassoc_of% hp]

private theorem cancelIsoTail {C : Type*} [Category C] {U V W T : C}
    (a : U ⟶ V) (b : V ⟶ W) (e : T ≅ W) : a ≫ (b ≫ e.inv) ≫ e.hom = a ≫ b := by
  simp [Category.assoc]

open HomologicalComplex in
private def splitEquivOfIso {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    {K : CochainComplex C ℤ} {B₀ B₁ V₀ : C} (hk : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → IsZero (K.X n))
    (a : K.X 0 ≅ B₀) (b : K.X 1 ≅ B₁)
    (p : B₀ ⟶ V₀) (j : V₀ ⟶ B₀) (d : B₀ ⟶ B₁) (s : B₁ ⟶ B₀)
    (hd : K.d 0 1 = a.hom ≫ d ≫ b.inv) (hp : j ≫ p = 𝟙 V₀) (hj : j ≫ d = 0)
    (h0 : p ≫ j + d ≫ s = 𝟙 B₀) (h1 : s ≫ d = 𝟙 B₁) :
    HomotopyEquiv K ((single C (ComplexShape.up ℤ) 0).obj V₀) := by
  refine splitEquiv hk (a.hom ≫ p) (j ≫ a.inv) (b.hom ≫ s ≫ a.inv) ?_ ?_ ?_ ?_
  · simp [Category.assoc, hp]
  · rw [hd]
    simp [Category.assoc, reassoc_of% hj]
  · rw [hd]
    simpa [Category.assoc, Preadditive.add_comp, Preadditive.comp_add] using
      congrArg (fun m : B₀ ⟶ B₀ => a.hom ≫ m ≫ a.inv) h0
  · rw [hd]
    simpa [Category.assoc] using congrArg (fun m : B₁ ⟶ B₁ => b.hom ≫ m ≫ b.inv) h1

private abbrev K : SheafComplex Z := (push.mapHomologicalComplex (ComplexShape.up ℤ)).obj F

private theorem incRet_open_eq (U : Opens Z) : (Opens.map i).obj ((Opens.map r).obj U) = U := by
  ext z
  change retFun (incFun z) ∈ U ↔ z ∈ U
  rw [show retFun (incFun z) = z from ri z]

private theorem counitIsIso (B : Z.Sheaf A) : IsIso (retAdj.counit.app B) := by
  let f := (TopCat.Sheaf.forget A Z).map (retAdj.counit.app B)
  have (U : (Opens Z)ᵒᵖ) : IsIso (f.app U) := by
    let m : op ((Opens.map i).obj ((Opens.map r).obj U.unop)) ⟶ U :=
      (homOfLE (incRet_open_le U.unop)).op
    change IsIso (B.obj.map m)
    have he : m = eqToHom (congrArg op (incRet_open_eq U.unop)) := Subsingleton.elim _ _
    rw [he]
    infer_instance
  have : IsIso f := NatIso.isIso_of_isIso_app f
  exact isIso_of_reflects_iso _ (TopCat.Sheaf.forget A Z)

private def K0 : K.X 0 ≅ zSky.obj W :=
  push.mapIso (HomologicalComplex.doubleXIso₀ sourceDifferential shape01) ≪≫ pushSkyW

private def K1 : K.X 1 ≅ zSky.obj V :=
  letI := counitIsIso (zSky.obj V)
  push.mapIso (HomologicalComplex.doubleXIso₁ sourceDifferential shape01 (by decide)) ≪≫ asIso (retAdj.counit.app (zSky.obj V))

private theorem zMap_comp {B C D : A} (f : B ⟶ C) (g : C ⟶ D) :
    zMap f ≫ zMap g = zMap (f ≫ g) := (zSky.map_comp f g).symm

private theorem zMap_add {B C : A} (f g : B ⟶ C) : zMap f + zMap g = zMap (f + g) :=
  (zSky.map_add (f := f) (g := g)).symm

private theorem push_sourceDifferential :
    push.map sourceDifferential ≫ retAdj.counit.app (zSky.obj V) = pushSkyW.hom ≫ zMap second := by
  exact (retAdj.homEquiv _ _).symm_apply_apply _

private theorem Kd : K.d 0 1 = K0.hom ≫ zMap second ≫ K1.inv := by
  rw [← cancel_mono K1.hom]
  let e0 : F.X 0 ≅ sky y W := HomologicalComplex.doubleXIso₀ sourceDifferential shape01
  let e1 : F.X 1 ≅ closedTerm := HomologicalComplex.doubleXIso₁ sourceDifferential shape01 (by decide)
  have h : push.map (F.d 0 1) = push.map (e0.hom ≫ sourceDifferential ≫ e1.inv) :=
    congrArg push.map (HomologicalComplex.double_d sourceDifferential shape01 (by decide))
  have h' : K.d 0 1 = push.map e0.hom ≫ push.map sourceDifferential ≫ push.map e1.inv := by
    change push.map (F.d 0 1) = _
    simpa only [Functor.map_comp] using h
  rw [h']
  change (push.map e0.hom ≫ push.map sourceDifferential ≫ push.map e1.inv) ≫
      (push.map e1.hom ≫ retAdj.counit.app (zSky.obj V)) =
    (push.map e0.hom ≫ pushSkyW.hom) ≫ (zMap second ≫ K1.inv) ≫ K1.hom
  have he1 : push.map e1.inv ≫ push.map e1.hom = 𝟙 _ := by
    rw [← push.map_comp, Iso.inv_hom_id]
    exact push.map_id _
  simp only [Category.assoc, reassoc_of% he1, push_sourceDifferential]
  exact congrArg (fun m => push.map e0.hom ≫ m) (cancelIsoTail pushSkyW.hom (zMap second) K1).symm

private theorem Ftwo : TwoTerm F := fun _ hn0 hn1 =>
  HomologicalComplex.isZero_double_X _ _ _ hn0 hn1

private def Khomotopy : HomotopyEquiv K G := by
  have hleft : left ≫ first = 𝟙 V := by ext a; rfl
  have hright : right ≫ second = 𝟙 V := by ext a; rfl
  have hzero : left ≫ second = 0 := by ext a; rfl
  have hbiprod : first ≫ left + second ≫ right = 𝟙 W := by
    ext a
    rcases a with ⟨a, b⟩
    change (a + 0, 0 + b) = (a, b)
    simp
  refine splitEquivOfIso (fun n h0 h1 => push.map_isZero (Ftwo n h0 h1)) K0 K1
    (zMap first) (zMap left) (zMap second) (zMap right) Kd ?_ ?_ ?_ ?_
  · rw [zMap_comp, hleft]
    exact zSky.map_id _
  · rw [zMap_comp, hzero]
    exact zSky.map_zero _ _
  · rw [zMap_comp, zMap_comp, zMap_add, hbiprod]
    exact zSky.map_id _
  · rw [zMap_comp, hright]
    exact zSky.map_id _

private abbrev atOpen {Y : TopCat.{0}} (U : Opens Y) : Y.Sheaf A ⥤ A where
  obj F := F.obj.obj (op U)
  map f := f.hom.app (op U)
  map_id _ := rfl
  map_comp _ _ := rfl

private instance (Y : TopCat.{0}) (U : Opens Y) : (atOpen U).Additive where
  map_add := rfl

private def hostOpen : Opens X := (Opens.map r).obj ⊤

private theorem small_le_host : openOnly ≤ hostOpen := fun _ _ => trivial

private def resHom (E : X.Sheaf A) : (atOpen hostOpen).obj E ⟶ (atOpen openOnly).obj E :=
  E.obj.map (homOfLE small_le_host).op

private theorem res_natural {E E' : X.Sheaf A} (f : E ⟶ E') :
    resHom E ≫ (atOpen openOnly).map f = (atOpen hostOpen).map f ≫ resHom E' :=
  f.hom.naturality _

private theorem ysmall : y ∈ openOnly := Alexandrov.self_mem_principalOpen y
private theorem yhost : y ∈ hostOpen := small_le_host ysmall
private theorem x_not_small : x ∉ openOnly := by
  change ¬ (2 : ℕ) ≤ 1
  decide

private def F0 : F.X 0 ≅ sky y W := HomologicalComplex.doubleXIso₀ sourceDifferential shape01
private def F1 : F.X 1 ≅ closedTerm := HomologicalComplex.doubleXIso₁ sourceDifferential shape01 (by decide)

private theorem res_sky : resHom (sky y W) = (skyIso yhost).hom ≫ (skyIso ysmall).inv := by
  change (skyscraperPresheaf y W).map (homOfLE small_le_host).op = _
  rw [skyscraperPresheaf_map, dif_pos ysmall]
  let p : ((sky y W).obj.obj (op hostOpen)) = W := if_pos yhost
  let q : ((sky y W).obj.obj (op openOnly)) = W := if_pos ysmall
  change eqToHom _ = eqToHom p ≫ eqToHom q.symm
  exact (eqToHom_trans p q.symm).symm

private theorem res_injective : Function.Injective (resHom (F.X 0)) := by
  have h : resHom (F.X 0) = (atOpen hostOpen).map F0.hom ≫
      resHom (sky y W) ≫ (atOpen openOnly).map F0.inv := by
    rw [← (reassoc_of% res_natural F0.hom)]
    change resHom (F.X 0) = resHom (F.X 0) ≫
      ((atOpen openOnly).mapIso F0).hom ≫ ((atOpen openOnly).mapIso F0).inv
    rw [Iso.hom_inv_id, Category.comp_id]
  let iso := (atOpen hostOpen).mapIso F0 ≪≫ skyIso yhost ≪≫
    (skyIso ysmall).symm ≪≫ ((atOpen openOnly).mapIso F0).symm
  have hi : resHom (F.X 0) = iso.hom := by rw [h, res_sky]; simp [iso]
  rw [hi]
  exact AddCommGrpCat.injective_of_mono iso.hom

private theorem noExtension {H : SheafComplex X} (e : HomotopyEquiv F H)
    (hH : ((restrict i).obj H).X 0 ≅ G.X 0) : False := by
  let eval := atOpen openOnly
  have hzero1 : IsZero (eval.obj (F.X 1)) :=
    (skyZero (B := V) (U := (Opens.map i).obj openOnly) (p := z) x_not_small).of_iso (eval.mapIso F1)
  have hzeroNeg := eval.map_isZero (Ftwo (-1) (by decide) (by decide))
  have hright : eval.map (e.hom.f 0) ≫ eval.map (e.inv.f 0) = 𝟙 _ := by
    have he := e.homotopyHomInvId.comm 0
    rw [dNext_eq _ shape01, prevD_eq _ shapeMinus] at he
    have h' := congrArg eval.map he
    simp only [Functor.map_add, Functor.map_comp, HomologicalComplex.comp_f,
      HomologicalComplex.id_f] at h'
    rw [hzero1.eq_of_tgt (eval.map (F.d 0 1)) 0, hzeroNeg.eq_of_src (eval.map (F.d (-1) 0)) 0] at h'
    simpa only [zero_comp, comp_zero, zero_add, eval.map_id] using h'
  have hvsmall : Function.Injective (eval.map (e.hom.f 0)) := by
    have : IsSplitMono (eval.map (e.hom.f 0)) := ⟨⟨eval.map (e.inv.f 0), hright⟩⟩
    exact AddCommGrpCat.injective_of_mono _
  have hvhost : Function.Injective ((atOpen hostOpen).map (e.hom.f 0)) := by
    intro a b hab
    apply res_injective
    apply hvsmall
    have hn := res_natural (e.hom.f 0)
    change (resHom (F.X 0) ≫ eval.map (e.hom.f 0)) a =
      (resHom (F.X 0) ≫ eval.map (e.hom.f 0)) b
    rw [hn]
    exact congrArg (resHom (H.X 0)) hab
  let eF : (atOpen hostOpen).obj (F.X 0) ≅ W := (atOpen hostOpen).mapIso F0 ≪≫ skyIso yhost
  let hRet : (TopCat.Sheaf.pullback A i).obj (H.X 0) ≅ push.obj (H.X 0) := retIso.app _
  let eH : (atOpen hostOpen).obj (H.X 0) ≅ V :=
    (atOpen (⊤ : Opens Z)).mapIso (hRet.symm ≪≫ hH ≪≫ HomologicalComplex.singleObjXSelf _ _ _) ≪≫
      skyIso (by trivial)
  let f : W ⟶ V := eF.inv ≫ (atOpen hostOpen).map (e.hom.f 0) ≫ eH.hom
  have hf : Function.Injective f :=
    (AddCommGrpCat.injective_of_mono eH.hom).comp (hvhost.comp (AddCommGrpCat.injective_of_mono eF.inv))
  have hcard : Fintype.card (grp × grp) ≤ Fintype.card grp := Fintype.card_le_of_injective _ hf
  norm_num [grp, Fintype.card_prod, ZMod.card] at hcard

theorem application : type_of% @OMA.S_mo_218328.main := by
  refine ⟨X, Z, i, F, G, i_closed, Ftwo, ?_, ?_, ?_⟩
  · intro n h0 _
    exact HomologicalComplex.isZero_single_obj_X _ _ _ n h0
  · let e := (NatIso.mapHomologicalComplex retIso (ComplexShape.up ℤ)).app F
    exact ⟨(HomotopyEquiv.ofIso e).trans Khomotopy⟩
  · rintro ⟨H, ⟨h⟩, hh⟩
    exact noExtension h (hh 0).some

end OMA.P_mo_218328

theorem OMA.solution : type_of% @OMA.S_mo_218328.main := OMA.P_mo_218328.application
