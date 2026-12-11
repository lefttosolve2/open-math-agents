import OMAStatements.S_mo_491828
import Mathlib.Logic.Function.Basic

namespace OMA.Mo491828
open OMA.S_mo_491828

variable {A : SymMonCat}

private theorem small_ext {F G : SmallPSh A} {p q : SmallPShHom F G}
    (h : ∀ a x, p.app a x = q.app a x) : p = q := by
  have e : p.app = q.app := funext fun a => funext (h a)
  cases p
  cases q
  cases e
  rfl

private theorem large_ext {F G : LargePSh A} {p q : LargePShHom F G}
    (h : ∀ a x, p.app a x = q.app a x) : p = q := by
  have e : p.app = q.app := funext fun a => funext (h a)
  cases p
  cases q
  cases e
  rfl

private theorem meta_ext {F G : MetaPSh A} {p q : MetaPShHom F G}
    (h : ∀ a x, p.app a x = q.app a x) : p = q := by
  have e : p.app = q.app := funext fun a => funext (h a)
  cases p
  cases q
  cases e
  rfl

private def elem {F : SmallPSh A} {a : A.Obj} (x : F.obj a) :
    SmallPShHom (smallYoneda A a) F where
  app _ f := F.map f x
  nat f g := F.map_comp g f x

private theorem elem_eval {F : SmallPSh A} {a : A.Obj}
    (p : SmallPShHom (smallYoneda A a) F) : elem (p.app a (A.id a)) = p := by
  apply small_ext
  intro b f
  have h := p.nat f (A.id a)
  change p.app b (A.comp (A.id a) f) = _ at h
  rw [A.id_comp] at h
  exact h.symm

private theorem elem_id (a : A.Obj) :
    elem (F := smallYoneda A a) (A.id a) = SmallPShHom.id (smallYoneda A a) := by
  apply small_ext
  exact fun _ f => A.id_comp f

private theorem elem_yoneda {a b : A.Obj} (f : A.Hom a b) :
    elem (F := smallYoneda A b) f = smallYonedaMap f := rfl

private theorem elem_map {F : SmallPSh A} {a b : A.Obj} (f : A.Hom a b)
    (x : F.obj b) : elem (F.map f x) = SmallPShHom.comp (elem x) (smallYonedaMap f) := by
  apply small_ext
  exact fun _ g => (F.map_comp f g x).symm

private theorem elem_app {F G : SmallPSh A} (p : SmallPShHom F G) {a : A.Obj}
    (x : F.obj a) : elem (p.app a x) = SmallPShHom.comp p (elem x) := by
  apply small_ext
  exact fun _ f => (p.nat f x).symm

private theorem yoneda_bij (F : SmallPSh A) (a : A.Obj) :
    Function.Bijective ((precompLargeYonedaToLift A F).app a) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun x => ULift.up (elem x.down), ?_, ?_⟩
  · intro p
    exact congrArg ULift.up (elem_eval p.down)
  · intro x
    exact congrArg ULift.up (F.map_id a x.down)

private theorem unit_bij (a : A.Obj) : Function.Bijective ((precompUnitMap A).app a) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun p => ULift.up (p.down.app a (A.id a)), ?_, ?_⟩
  · intro f
    exact congrArg ULift.up (A.comp_id f.down)
  · intro p
    exact congrArg ULift.up ((elem_yoneda _).symm.trans (elem_eval p.down))

private def dayBackAt (X Y : MetaPSh A) {F G : SmallPSh A} (x : X.obj F)
    (y : Y.obj G) (a : A.Obj) :
    (smallDayConv A F G).obj a →
      (largeDayConv A (precompYoneda A X) (precompYoneda A Y)).obj a :=
  Quot.lift
    (fun d => Quot.mk _ ⟨d.a₁, d.a₂, X.map (elem d.x₁) x, Y.map (elem d.x₂) y, d.mor⟩)
    (by
      intro _ _ h
      cases h with
      | step u v p q m =>
        dsimp only
        rw [elem_map, elem_map, X.map_comp, Y.map_comp]
        exact Quot.sound (LargeDayRel.step u v _ _ m))

private theorem dayBackAt_map {X Y : MetaPSh A} {F G F' G' : SmallPSh A}
    (α : SmallPShHom F F') (β : SmallPShHom G G')
    (x : X.obj F') (y : Y.obj G') (a : A.Obj) (z : (smallDayConv A F G).obj a) :
    dayBackAt X Y (X.map α x) (Y.map β y) a z =
      dayBackAt X Y x y a ((smallDayMap α β).app a z) := by
  revert z
  refine Quot.ind ?_
  intro d
  change Quot.mk _ (LargeDayGen.mk d.a₁ d.a₂ (X.map (elem d.x₁) (X.map α x))
    (Y.map (elem d.x₂) (Y.map β y)) d.mor) =
    Quot.mk (@LargeDayRel A (precompYoneda A X) (precompYoneda A Y) a)
      ⟨d.a₁, d.a₂, X.map (elem (α.app _ d.x₁)) x, Y.map (elem (β.app _ d.x₂)) y, d.mor⟩
  rw [elem_app, elem_app, X.map_comp, Y.map_comp]

private def dayBack (X Y : MetaPSh A) (a : A.Obj) :
    (precompYoneda A (metaDayConv A X Y)).obj a →
    (largeDayConv A (precompYoneda A X) (precompYoneda A Y)).obj a :=
  Quot.lift
    (fun d => dayBackAt X Y d.x₁ d.x₂ a (d.mor.app a (A.id a)))
    (by
      intro _ _ h
      cases h with
      | step α β x y φ =>
        exact dayBackAt_map α β x y a (φ.app a (A.id a)))

private theorem day_left (X Y : MetaPSh A) (a : A.Obj) :
    Function.LeftInverse (dayBack X Y a) ((precompDayMap A X Y).app a) := by
  intro z
  revert z
  refine Quot.ind ?_
  intro d
  cases d with
  | mk b c x y m =>
    change X.obj (smallYoneda A b) at x
    change Y.obj (smallYoneda A c) at y
    change Quot.mk (@LargeDayRel A (precompYoneda A X) (precompYoneda A Y) a)
      (LargeDayGen.mk b c
      (X.map (elem (F := smallYoneda A b) (A.id b)) x)
      (Y.map (elem (F := smallYoneda A c) (A.id c)) y)
      (A.comp m (A.id a))) = Quot.mk _ ⟨b, c, x, y, m⟩
    rw [elem_id, elem_id, X.map_id, Y.map_id, A.comp_id]

private theorem day_on_generator (X Y : MetaPSh A) (a : A.Obj) (d : MetaDayGen X Y (smallYoneda A a))
    (s : SmallDayGen d.G₁ d.G₂ a) (hs : d.mor.app a (A.id a) = Quot.mk _ s) :
    (precompDayMap A X Y).app a (dayBackAt X Y d.x₁ d.x₂ a (Quot.mk _ s)) =
      Quot.mk _ d := by
  let t : SmallPShHom (smallYoneda A a)
      (smallDayConv A (smallYoneda A s.a₁) (smallYoneda A s.a₂)) := {
    app := fun b g => Quot.mk _ ⟨s.a₁, s.a₂, A.id s.a₁, A.id s.a₂, A.comp s.mor g⟩
    nat := fun f g => by
      change Quot.mk _ (SmallDayGen.mk (A := A) (F := smallYoneda A s.a₁)
        (G := smallYoneda A s.a₂) s.a₁ s.a₂ (A.id s.a₁) (A.id s.a₂)
        (A.comp s.mor (A.comp g f))) =
        Quot.mk _ ⟨s.a₁, s.a₂, A.id s.a₁, A.id s.a₂, A.comp (A.comp s.mor g) f⟩
      rw [A.comp_assoc] }
  have ht : SmallPShHom.comp (smallDayMap (elem s.x₁) (elem s.x₂)) t = d.mor := by
    apply small_ext
    intro b g
    have h := d.mor.nat g (A.id a)
    change d.mor.app b (A.comp (A.id a) g) =
      (smallDayConv A d.G₁ d.G₂).map g (d.mor.app a (A.id a)) at h
    rw [A.id_comp, hs] at h
    change Quot.mk _ (SmallDayGen.mk s.a₁ s.a₂
      (d.G₁.map (A.id s.a₁) s.x₁) (d.G₂.map (A.id s.a₂) s.x₂) (A.comp s.mor g)) =
      d.mor.app b g
    rw [d.G₁.map_id, d.G₂.map_id]
    exact h.symm
  change Quot.mk _ ⟨smallYoneda A s.a₁, smallYoneda A s.a₂,
    X.map (elem s.x₁) d.x₁, Y.map (elem s.x₂) d.x₂, t⟩ = Quot.mk _ d
  refine (Quot.sound (MetaDayRel.step (elem s.x₁) (elem s.x₂) d.x₁ d.x₂ t)).trans ?_
  rw [ht]

private theorem day_bij (X Y : MetaPSh A) (a : A.Obj) :
    Function.Bijective ((precompDayMap A X Y).app a) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨dayBack X Y a, day_left X Y a, ?_⟩
  intro z
  revert z
  refine Quot.ind ?_
  intro d
  change (precompDayMap A X Y).app a (dayBackAt X Y d.x₁ d.x₂ a (d.mor.app a (A.id a))) =
    Quot.mk _ d
  generalize he : d.mor.app a (A.id a) = q
  revert q
  exact Quot.ind (fun s hs => day_on_generator X Y a d s hs)

private def lanBack (H : LargePSh A) (a : A.Obj) :
    (precompYoneda A (lanYoneda A H)).obj a → H.obj a :=
  Quot.lift (fun d => H.map (d.mor.app a (A.id a)) d.val)
    (by
      intro _ _ h
      cases h with
      | step f x p =>
        exact (H.map_comp f (p.app a (A.id a)) x).symm)

private theorem lan_bij (H : LargePSh A) (a : A.Obj) :
    Function.Bijective ((lanUnit A H).app a) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨lanBack H a, H.map_id a, ?_⟩
  refine Quot.ind ?_
  intro d
  change Quot.mk _ ⟨a, H.map (d.mor.app a (A.id a)) d.val,
    SmallPShHom.id (smallYoneda A a)⟩ = Quot.mk _ d
  refine (Quot.sound (LanRel.step (d.mor.app a (A.id a)) d.val
    (SmallPShHom.id (smallYoneda A a)))).trans ?_
  have h := (elem_yoneda (d.mor.app a (A.id a))).symm.trans (elem_eval d.mor)
  change Quot.mk _ (LanGen.mk d.a d.val (smallYonedaMap (d.mor.app a (A.id a)))) =
    Quot.mk _ d
  rw [h]

private def lanRestrict {H : LargePSh A} {X : MetaPSh A}
    (τ : MetaPShHom (lanYoneda A H) X) : LargePShHom H (precompYoneda A X) where
  app a x := τ.app _ ((lanUnit A H).app a x)
  nat {a b} f x := by
    rw [(lanUnit A H).nat f x]
    exact τ.nat (smallYonedaMap f) ((lanUnit A H).app b x)

private def lanExtend {H : LargePSh A} {X : MetaPSh A}
    (σ : LargePShHom H (precompYoneda A X)) : MetaPShHom (lanYoneda A H) X where
  app F := Quot.lift (fun d => X.map d.mor (σ.app d.a d.val))
    (by
      intro _ _ h
      cases h with
      | step f x p =>
        have h := σ.nat f x
        change σ.app _ (H.map f x) = X.map (smallYonedaMap f) (σ.app _ x) at h
        dsimp only
        rw [h]
        exact (X.map_comp (smallYonedaMap f) p (σ.app _ x)).symm)
  nat p := Quot.ind (fun d => X.map_comp d.mor p (σ.app d.a d.val))

private def lanEquiv (H : LargePSh A) (X : MetaPSh A) :
    MetaPShHom (lanYoneda A H) X ≃ LargePShHom H (precompYoneda A X) where
  toFun := lanRestrict
  invFun := lanExtend
  left_inv τ := by
    apply meta_ext
    intro F
    refine Quot.ind ?_
    intro d
    have h := τ.nat d.mor ((lanUnit A H).app d.a d.val)
    change τ.app F (Quot.mk _ d) =
      X.map d.mor (τ.app _ ((lanUnit A H).app d.a d.val)) at h
    exact h.symm
  right_inv σ := by
    apply large_ext
    intro a x
    exact X.map_id (smallYoneda A a) (σ.app a x)

private def ranElem (H : LargePSh A) (a : A.Obj) (x : H.obj a) :
    LargePShHom (liftPSh A (smallYoneda A a)) H where
  app _ f := H.map f.down x
  nat f g := H.map_comp g.down f x

private theorem ran_bij (H : LargePSh A) (a : A.Obj) :
    Function.Bijective ((ranCounit A H).app a) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨ranElem H a, ?_, H.map_id a⟩
  intro p
  apply large_ext
  intro b f
  have h := p.nat f.down (ULift.up (A.id a))
  change p.app b (ULift.up (A.comp (A.id a) f.down)) =
    H.map f.down (p.app a (ULift.up (A.id a))) at h
  rw [A.id_comp] at h
  exact h.symm

private def ranExtend {H : LargePSh A} {X : MetaPSh A}
    (σ : LargePShHom (precompYoneda A X) H) : MetaPShHom X (ranYoneda A H) where
  app F x := {
    app := fun a p => σ.app a (X.map (elem p.down) x)
    nat := fun f p => by
      change σ.app _ (X.map (elem (F.map f p.down)) x) =
        H.map f (σ.app _ (X.map (elem p.down) x))
      rw [elem_map, X.map_comp]
      exact σ.nat f _ }
  nat p x := by
    apply large_ext
    intro a u
    change σ.app a (X.map (elem u.down) (X.map p x)) =
      σ.app a (X.map (elem (p.app a u.down)) x)
    rw [elem_app, X.map_comp]

private def ranRestrict {H : LargePSh A} {X : MetaPSh A}
    (τ : MetaPShHom X (ranYoneda A H)) : LargePShHom (precompYoneda A X) H where
  app a x := (ranCounit A H).app a (τ.app _ x)
  nat {a b} f x := by
    change X.obj (smallYoneda A b) at x
    change (ranCounit A H).app _ (τ.app _ (X.map (smallYonedaMap f) x)) = _
    rw [τ.nat]
    exact (ranCounit A H).nat f (τ.app _ x)

private def ranEquiv (H : LargePSh A) (X : MetaPSh A) :
    LargePShHom (precompYoneda A X) H ≃ MetaPShHom X (ranYoneda A H) where
  toFun := ranExtend
  invFun := ranRestrict
  left_inv σ := by
    apply large_ext
    intro a x
    change X.obj (smallYoneda A a) at x
    change σ.app a (X.map (elem (F := smallYoneda A a) (A.id a)) x) = σ.app a x
    rw [elem_id, X.map_id]
  right_inv τ := by
    apply meta_ext
    intro F x
    apply large_ext
    intro a u
    have h := congrArg (fun p : (ranYoneda A H).obj (smallYoneda A a) =>
      p.app a (ULift.up (A.id a))) (τ.nat (elem u.down) x)
    change (τ.app _ (X.map (elem u.down) x)).app a (ULift.up (A.id a)) =
      (τ.app F x).app a (ULift.up (F.map (A.id a) u.down)) at h
    rw [F.map_id] at h
    exact h

end OMA.Mo491828

open OMA.Mo491828 in
theorem OMA.solution : type_of% @OMA.S_mo_491828.main :=
  ⟨fun _ => yoneda_bij, fun _ => unit_bij, fun _ => day_bij,
    fun _ H X => ⟨lanEquiv H X⟩, fun _ => lan_bij,
    fun _ X H => ⟨ranEquiv H X⟩, fun _ => ran_bij⟩
