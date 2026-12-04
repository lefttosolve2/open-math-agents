import OMAStatements.S_mo_500554

open CategoryTheory CategoryTheory.Limits

namespace OMA.Counter

universe u v ua va ub vb uc vc

inductive Lab where
  | root | left | right

def le (p q : Lab) : Prop := p = .root ∨ p = q

theorem lr (p : Lab) : le p p := Or.inr rfl

theorem lt' {p q r : Lab} (h : le p q) (k : le q r) : le p r := by
  rcases h with h | rfl
  · exact Or.inl h
  · exact k

def bits : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × bits n

abbrev C := ULift.{u} (Lab × ℕ)

structure CH (X Y : C.{u}) : Type v where
  order : le X.down.1 Y.down.1
  val : bits X.down.2 → bits Y.down.2

theorem ch_ext {X Y : C.{u}} {f g : CH.{u,v} X Y}
    (h : ∀ x, f.val x = g.val x) : f = g := by
  cases f; cases g; congr; exact funext h

instance : Category.{v} C.{u} where
  Hom := CH
  id X := ⟨lr X.down.1, id⟩
  comp f g := ⟨lt' f.order g.order, g.val ∘ f.val⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

inductive B : Type u where
  | free (p : Lab) (n : ℕ)
  | bad (p : Lab)

def lab : B.{u} → Lab
  | .free p _ | .bad p => p

def dim : B.{u} → ℕ
  | .free _ n => n+1
  | .bad _ => 0

def flip : (X : B.{u}) → bits (dim X) → bits (dim X)
  | .free _ _, x => (!x.1, x.2)
  | .bad _, x => x

theorem flip_flip (X : B.{u}) (x : bits (dim X)) : flip X (flip X x) = x := by
  cases X with
  | free p n => cases x with | mk t z => cases t <;> rfl
  | bad p => rfl

def extra : B.{u} → Type
  | .free _ _ => Empty
  | .bad .left => Bool
  | .bad _ => Unit

structure BH (X Y : B.{u}) : Type v where
  order : le (lab X) (lab Y)
  val : bits (dim X) → bits (dim Y)
  eqv : ∀ x, val (flip X x) = flip Y (val x)
  invis : extra X → extra Y

theorem bh_ext {X Y : B.{u}} {f g : BH.{u,v} X Y}
    (h : ∀ x, f.val x = g.val x) (k : ∀ x, f.invis x = g.invis x) : f = g := by
  cases f; cases g; congr
  · exact funext h
  · exact funext k

instance : Category.{v} B.{u} where
  Hom := BH
  id X := ⟨lr (lab X), id, fun _ => rfl, id⟩
  comp f g := ⟨lt' f.order g.order, g.val ∘ f.val,
    fun x => (congrArg g.val (f.eqv x)).trans (g.eqv _), g.invis ∘ f.invis⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev U : @Functor B.{ub} (by infer_instance : Category.{vb} B.{ub})
    C.{uc} (by infer_instance : Category.{vc} C.{uc}) where
  obj X := ⟨(lab X, dim X)⟩
  map f := ⟨BH.order f, BH.val f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev F : @Functor C.{uc} (by infer_instance : Category.{vc} C.{uc})
    B.{ub} (by infer_instance : Category.{vb} B.{ub}) where
  obj X := .free X.down.1 X.down.2
  map f := ⟨CH.order f, fun x => (x.1, CH.val f x.2), fun _ => rfl, Empty.elim⟩
  map_id _ := by
    apply bh_ext
    · rintro ⟨t,x⟩; rfl
    · intro x; exact x.elim
  map_comp _ _ := by
    apply bh_ext
    · intro x; rfl
    · intro x; exact x.elim

def act (X : B.{u}) (t : Bool) (x : bits (dim X)) : bits (dim X) :=
  if t then flip X x else x

abbrev G := U.{ub,vb,uc,vc} ⋙ F.{ub,vb,uc,vc}

abbrev eps : G.{ub,vb,uc,vc} ⟶ 𝟭 B.{ub} where
  app X := ⟨lr (lab X), fun x => act X x.1 x.2, by
    rintro ⟨t,x⟩
    change act X (!t) x = flip X (act X t x)
    cases t
    · rfl
    · exact (flip_flip X x).symm, Empty.elim⟩
  naturality := by
    intro X Y f
    apply bh_ext
    · rintro ⟨t,x⟩
      cases t with
      | false => rfl
      | true => exact (BH.eqv f x).symm
    · intro x; exact x.elim

abbrev adj : F.{ub,vb,uc,vc} ⊣ U.{ub,vb,uc,vc} where
  unit := {
    app := fun X => ⟨lr X.down.1, fun x => (false,x)⟩
    naturality := by intros; rfl }
  counit := eps.{ub,vb,uc,vc}
  left_triangle_components X := by
    apply bh_ext
    · rintro ⟨t,x⟩
      cases t <;> rfl
    · intro x; exact x.elim
  right_triangle_components X := by
    apply ch_ext
    intro x
    rfl

abbrev anchor : B.{u} := .bad .root

def fromRoot (X : B.{u}) (x : extra X) : BH.{u,v} anchor X :=
  match X with
  | .free _ _ => x.elim
  | .bad _ => ⟨Or.inl rfl, fun _ => (), fun _ => rfl, fun _ => x⟩

theorem fromRoot_invis (X : B.{u}) (x : extra X) :
    BH.invis (fromRoot.{u,v} X x) () = x := by
  cases X with
  | free p n => exact x.elim
  | bad p => rfl

abbrev bcomp {X Y Z : B.{u}} (f : BH.{u,v} X Y) (g : BH.{u,v} Y Z) : BH.{u,v} X Z :=
  (show X ⟶ Y from f) ≫ (show Y ⟶ Z from g)

theorem fromRoot_comp {X Y : B.{u}} (x : extra X) (f : BH.{u,v} X Y) :
    bcomp (fromRoot X x) f = fromRoot Y (f.invis x) := by
  cases X with
  | free p n => exact x.elim
  | bad p =>
    cases Y with
    | free q n => exact (f.invis x).elim
    | bad q =>
      apply bh_ext
      · intro t; rfl
      · intro t; rfl

theorem anchor_of_fixed (Y : B.{u}) (hl : lab Y = .root)
    (y : bits (dim Y)) (he : y = flip Y y) : Y = anchor := by
  cases Y with
  | bad p => exact congrArg B.bad hl
  | free p n =>
    have h := congrArg Prod.fst he
    rcases y with ⟨s,z⟩
    cases s <;> cases h

abbrev leftMap := Functor.whiskerRight eps.{ub,vb,uc,vc} G.{ub,vb,uc,vc}
abbrev rightMap := Functor.whiskerLeft G.{ub,vb,uc,vc} eps.{ub,vb,uc,vc}

section

variable {H : @Functor B.{ub} (by infer_instance : Category.{vb} B.{ub})
    B.{ub} (by infer_instance : Category.{vb} B.{ub})}
variable (t : G.{ub,vb,uc,vc} ⟶ H)

abbrev Rel := leftMap.{ub,vb,uc,vc} ≫ t = rightMap.{ub,vb,uc,vc} ≫ t

theorem trel (h : Rel t) (X : B.{ub}) (x : bits (dim X)) :
    BH.val (t.app X) (false, flip X x) = BH.val (t.app X) (true, x) := by
  exact congrArg (fun k : G.{ub,vb,uc,vc} ⋙ G.{ub,vb,uc,vc} ⟶ H => BH.val (k.app X) (false, true, x)) h

theorem teqv (ht : Rel t) (X : B.{ub}) (x : bits (dim X)) :
    BH.val (t.app X) (false, flip X x) = flip (H.obj X) (BH.val (t.app X) (false, x)) :=
  (trel t ht X x).trans (BH.eqv (t.app X) (false, x))

theorem lab_anchor (t : G.{ub,vb,uc,vc} ⟶ H) : lab (H.obj anchor) = .root := by
  let l : B.{ub} := .bad .left
  let r : B.{ub} := .bad .right
  have hl : lab (H.obj l) = .left := by
    have h : le .left (lab (H.obj l)) := BH.order (t.app l)
    rcases h with h | h
    · cases h
    · exact h.symm
  have hr : lab (H.obj r) = .right := by
    have h : le .right (lab (H.obj r)) := BH.order (t.app r)
    rcases h with h | h
    · cases h
    · exact h.symm
  have h₁ : le (lab (H.obj anchor)) (lab (H.obj l)) :=
    BH.order (H.map (fromRoot l (false : Bool)))
  have h₂ : le (lab (H.obj anchor)) (lab (H.obj r)) :=
    BH.order (H.map (fromRoot r (() : Unit)))
  rw [hl] at h₁
  rw [hr] at h₂
  rcases h₁ with h | h
  · exact h
  · rcases h₂ with k | k
    · exact k
    · cases h.symm.trans k

theorem obj_anchor (t : G.{ub,vb,uc,vc} ⟶ H) (ht : Rel t) : H.obj anchor = anchor :=
  anchor_of_fixed _ (lab_anchor t) _ (teqv t ht anchor ())

def desc (h : Rel t) (e : extra (H.obj anchor)) : 𝟭 B.{ub} ⟶ H where
  app X :=
    let o := BH.order (t.app X)
    ⟨o, fun x => BH.val (t.app X) (false,x), teqv t h X,
      fun x => BH.invis (H.map (fromRoot X x)) e⟩
  naturality := by
    intro X Y f
    apply bh_ext
    · intro x
      exact congrArg (fun k : G.{ub,vb,uc,vc}.obj X ⟶ H.obj Y => BH.val k (false,x)) (t.naturality f)
    · intro x
      change BH.invis (H.map (fromRoot Y (BH.invis f x))) e =
        BH.invis (H.map f) (BH.invis (H.map (fromRoot X x)) e)
      rw [← fromRoot_comp x f]
      change BH.invis (H.map (fromRoot X x ≫ f)) e = _
      rw [H.map_comp]
      rfl

variable (ht : Rel t)

theorem fac (e : extra (H.obj anchor)) : eps.{ub,vb,uc,vc} ≫ desc t ht e = t := by
  apply NatTrans.ext
  funext X
  apply bh_ext
  · rintro ⟨b,x⟩
    cases b
    · rfl
    · exact trel t ht X x
  · intro x; exact x.elim

theorem uniq (e : extra (H.obj anchor)) (m : 𝟭 B.{ub} ⟶ H) (hm : eps.{ub,vb,uc,vc} ≫ m = t) :
    m = desc t ht e := by
  apply NatTrans.ext
  funext X
  apply bh_ext
  · intro x
    exact congrArg (fun k : G.{ub,vb,uc,vc} ⟶ H => BH.val (k.app X) (false,x)) hm
  · intro x
    have eq : BH.invis (m.app anchor) () = e := by
      have ss : Subsingleton (extra (H.obj anchor)) := by
        rw [obj_anchor t ht]
        exact inferInstanceAs (Subsingleton Unit)
      exact ss.elim _ _
    have h := congrArg (fun k : anchor ⟶ H.obj X => BH.invis k ()) (m.naturality (fromRoot X x))
    change BH.invis (m.app X) (BH.invis (fromRoot X x) ()) =
      BH.invis (H.map (fromRoot X x)) (BH.invis (m.app anchor) ()) at h
    rw [fromRoot_invis, eq] at h
    exact h

end

abbrev fork : Cofork leftMap.{ub,vb,uc,vc} rightMap.{ub,vb,uc,vc} :=
  Cofork.ofπ eps.{ub,vb,uc,vc} (by
    apply NatTrans.ext
    funext X
    exact eps.{ub,vb,uc,vc}.naturality (eps.{ub,vb,uc,vc}.app X))

def coeq : IsColimit (fork.{ub,vb,uc,vc}) := by
  refine Cofork.IsColimit.mk' _ (fun s => ?_)
  let e : extra (s.pt.obj anchor) := (obj_anchor s.π s.condition).symm ▸ (() : extra anchor)
  exact ⟨desc s.π s.condition e, fac s.π s.condition e, fun hm => uniq s.π s.condition e _ hm⟩

abbrev A := ULift.{u} Lab

structure AH (p q : A.{u}) : Type v where
  order : le p.down q.down

instance {p q : A.{u}} : Subsingleton (AH.{u,v} p q) :=
  ⟨fun f g => by cases f; cases g; rfl⟩

instance : Category.{v} A.{u} where
  Hom := AH
  id p := ⟨lr p.down⟩
  comp f g := ⟨lt' f.order g.order⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance : @HasCoequalizers A.{u} (by infer_instance : Category.{v} A.{u}) := by
  refine @hasCoequalizers_of_hasColimit_parallelPair _ _ ?_
  intro p q f g
  have e : f = g := Subsingleton.elim (α := AH.{u,v} p q) _ _
  exact HasColimit.mk ⟨_, isColimitIdCofork e⟩

def seed (p : Lab) : extra (B.bad p : B.{u}) :=
  match p with
  | .root => ()
  | .left => false
  | .right => ()

def aInvis (p q : Lab) : extra (B.bad p : B.{u}) → extra (B.bad q : B.{u}) :=
  match p,q with
  | .left,.left => id
  | _,q => fun _ => seed q

abbrev R : @Functor A.{ua} (by infer_instance : Category.{va} A.{ua})
    B.{ub} (by infer_instance : Category.{vb} B.{ub}) where
  obj p := .bad p.down
  map {p q} f := ⟨AH.order f, fun _ => (), fun _ => rfl, aInvis p.down q.down⟩
  map_id p := by
    apply bh_ext
    · intro x; cases x; rfl
    · rcases p with ⟨p⟩
      cases p <;> intro x <;> rfl
  map_comp {p q r} f g := by
    apply bh_ext
    · intro x; rfl
    · rcases p with ⟨p⟩
      rcases q with ⟨q⟩
      rcases r with ⟨r⟩
      have hf := AH.order f
      cases p <;> cases q <;> cases r <;> intro x <;>
        first | rfl | (rcases hf with h | h <;> cases h)

abbrev P : @Functor C.{uc} (by infer_instance : Category.{vc} C.{uc})
    A.{ua} (by infer_instance : Category.{va} A.{ua}) where
  obj x := ⟨x.down.1⟩
  map f := ⟨CH.order f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev adjR : P.{ua,va,uc,vc} ⊣ (R.{ua,va,ub,vb} ⋙ U.{ub,vb,uc,vc}) where
  unit := { app := fun X => ⟨lr X.down.1, fun _ => ()⟩
            naturality := by intros; rfl }
  counit := { app := fun X => ⟨lr X.down⟩
              naturality := by intros; rfl }
  left_triangle_components _ := rfl
  right_triangle_components _ := by
    apply ch_ext
    intro x
    cases x
    rfl

abbrev bcollapse : R.{ua,va,ub,vb} ⟶ R.{ua,va,ub,vb} where
  app p := ⟨lr p.down, id, fun _ => rfl, fun _ => seed p.down⟩
  naturality := by
    rintro ⟨p⟩ ⟨q⟩ f
    apply bh_ext
    · intro x; rfl
    · cases p <;> cases q <;> intro x <;> rfl

theorem notEpi : ¬ Epi (Functor.whiskerLeft R.{ua,va,ub,vb} eps.{ub,vb,uc,vc}) := by
  intro h
  let e := Functor.whiskerLeft R.{ua,va,ub,vb} eps.{ub,vb,uc,vc}
  have ec : e ≫ (𝟙 R.{ua,va,ub,vb}) = e ≫ bcollapse.{ua,va,ub,vb} := by
    apply NatTrans.ext
    funext X
    apply bh_ext
    · intro x; rfl
    · intro x; exact x.elim
  have bad := h.left_cancellation _ _ ec
  have hfalse := congrArg (fun k : R.{ua,va,ub,vb} ⟶ R.{ua,va,ub,vb} => BH.invis (k.app ⟨.left⟩) true) bad
  cases hfalse

end OMA.Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500554.main) := by
  intro h
  open OMA.Counter in
    exact notEpi (h R U F P adj adjR coeq)
