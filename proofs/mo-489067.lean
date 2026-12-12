import OMAStatements.S_mo_489067
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

open OMA.S_mo_489067

namespace OMA.P_mo_489067

abbrev Fiber (G : Groupoid) (x : G.Obj) := (trivialTorsor G x).T

abbrev Hom (G : Groupoid) (x y : G.Obj) :=
  { m : G.Mor // G.src m = x ∧ G.tgt m = y }

def unitPoint (G : Groupoid) (x : G.Obj) : Fiber G x := ⟨G.id x, G.src_id x⟩

def pre {G : Groupoid} {x y : G.Obj} (m : Hom G x y) (p : Fiber G y) : Fiber G x :=
  ⟨G.comp p.val m.val (p.property.trans m.property.2.symm),
    (G.src_comp _ _ _).trans m.property.1⟩

def reverse {G : Groupoid} {x y : G.Obj} (m : Hom G x y) : Hom G y x :=
  ⟨G.inv m.val, (G.src_inv _).trans m.property.2, (G.tgt_inv _).trans m.property.1⟩

lemma leftId {G : Groupoid} (p : G.Mor) (z : G.Obj) (hz : z = G.tgt p)
    (h : G.src (G.id z) = G.tgt p) : G.comp (G.id z) p h = p := by
  subst z
  exact G.id_comp p

lemma rightId {G : Groupoid} (p a : G.Mor) (h : G.src p = G.tgt a)
    (ha : a = G.id (G.src p)) : G.comp p a h = p := by
  subst a
  exact G.comp_id p

lemma preCancel {G : Groupoid} {x y : G.Obj} (m : Hom G x y) (p : Fiber G y) :
    pre (reverse m) (pre m p) = p := by
  apply Subtype.ext
  change G.comp (G.comp p.val m.val _) (G.inv m.val) _ = p.val
  rw [← G.comp_assoc p.val m.val (G.inv m.val) (G.tgt_inv m.val).symm
    (p.property.trans m.property.2.symm)]
  exact rightId _ _ _ ((G.comp_inv m.val).trans (congrArg G.id (m.property.2.trans p.property.symm)))

lemma preCancel' {G : Groupoid} {x y : G.Obj} (m : Hom G x y) (p : Fiber G x) :
    pre m (pre (reverse m) p) = p := by
  apply Subtype.ext
  change G.comp (G.comp p.val (G.inv m.val) _) m.val _ = p.val
  rw [← G.comp_assoc p.val (G.inv m.val) m.val (G.src_inv m.val)
    (p.property.trans (reverse m).property.2.symm)]
  exact rightId _ _ _ ((G.inv_comp m.val).trans (congrArg G.id (m.property.1.trans p.property.symm)))

def ofMor {G : Groupoid} {x y : G.Obj} (m : Hom G x y) :
    TorsorIso (trivialTorsor G x) (trivialTorsor G y) where
  toFun := pre (reverse m)
  invFun := pre m
  left_inv := preCancel' m
  right_inv := preCancel m
  f_compat _ := rfl
  g_compat _ := G.tgt_comp _ _ _
  act_compat p γ h := Subtype.ext (G.comp_assoc γ p.val (G.inv m.val) _ _).symm

lemma invAnchor {G : Groupoid} {x y : G.Obj}
    (φ : TorsorIso (trivialTorsor G x) (trivialTorsor G y)) (p : Fiber G y) :
    G.tgt (φ.invFun p).val = G.tgt p.val := by
  have h := (φ.g_compat (φ.invFun p)).symm
  rwa [φ.right_inv] at h

def toMor {G : Groupoid} {x y : G.Obj}
    (φ : TorsorIso (trivialTorsor G x) (trivialTorsor G y)) : Hom G x y :=
  ⟨(φ.invFun (unitPoint G y)).val, (φ.invFun (unitPoint G y)).property,
    (invAnchor φ _).trans (G.tgt_id y)⟩

lemma fromUnit {G : Groupoid} {x : G.Obj} (p : Fiber G x) :
    (trivialTorsor G x).act (unitPoint G x) p.val
      (p.property.trans (G.tgt_id x).symm) = p := by
  exact Subtype.ext (rightId _ _ _ (congrArg G.id p.property.symm))

lemma invPre {G : Groupoid} {x y : G.Obj}
    (φ : TorsorIso (trivialTorsor G x) (trivialTorsor G y)) (p : Fiber G y) :
    pre (toMor φ) p = φ.invFun p := by
  have h := φ.act_compat (φ.invFun (unitPoint G y)) p.val
    (p.property.trans (toMor φ).property.2.symm)
  change φ.toFun (pre (toMor φ) p) = _ at h
  apply Function.LeftInverse.injective φ.left_inv
  refine h.trans ?_
  have step (q : Fiber G y) (hs : G.src p.val = G.tgt q.val) (hq : q = unitPoint G y) :
      (trivialTorsor G y).act q p.val hs = p := by
    subst q
    exact fromUnit p
  exact (step _ _ (φ.right_inv _)).trans (φ.right_inv p).symm

def toEq {H : GroupData} {X S : Type} {A : GroupAction H X}
    (P : GroupoidTorsor (actionGroupoid H X A) S) : EquivGroupTorsor H X A S where
  T := P.T
  f := P.f
  f_surj := P.f_surj
  g := P.g
  act t h := P.act t (P.g t, h) rfl
  f_act _ _ := P.f_act _ _ _
  g_equiv _ _ := P.g_act _ _ _
  act_one := P.act_id
  act_mul t a b := by
    have h := P.act_comp t (P.g t, a) (P.g (P.act t (P.g t, a) rfl), b) rfl (P.g_act _ _ _)
    exact h
  shear_exists t u h := by
    obtain ⟨⟨x, a⟩, hx, ha⟩ := P.shear_exists t u h
    change x = P.g t at hx
    subst x
    exact ⟨a, ha⟩
  shear_unique _ _ _ h := congrArg Prod.snd (P.shear_unique _ _ _ rfl rfl h)

def ofEq {H : GroupData} {X S : Type} {A : GroupAction H X}
    (P : EquivGroupTorsor H X A S) : GroupoidTorsor (actionGroupoid H X A) S where
  T := P.T
  f := P.f
  f_surj := P.f_surj
  g := P.g
  act t γ _ := P.act t γ.2
  f_act _ _ _ := P.f_act _ _
  g_act t γ h := (P.g_equiv t γ.2).trans (congrArg (fun x => A.smul x γ.2) h.symm)
  act_id := P.act_one
  act_comp t γ δ _ _ := P.act_mul t γ.2 δ.2
  shear_exists t u h := by
    obtain ⟨a, ha⟩ := P.shear_exists t u h
    exact ⟨(P.g t, a), rfl, ha⟩
  shear_unique t γ δ hγ hδ h := Prod.ext (hγ.trans hδ.symm) (P.shear_unique t γ.2 δ.2 h)

def split : Groupoid where
  Obj := Bool
  Mor := Option Bool
  src := Option.isNone
  tgt := Option.isNone
  id x := if x then none else some false
  comp δ γ _ := γ.map (fun b => Bool.xor b (δ.getD false))
  inv := id
  src_id := by decide
  tgt_id := by decide
  src_comp := by decide
  tgt_comp := by decide
  comp_assoc := by decide
  id_comp := by decide
  comp_id := by decide
  src_inv := by decide
  tgt_inv := by decide
  inv_comp := by decide
  comp_inv := by decide

end OMA.P_mo_489067

open OMA.P_mo_489067

theorem OMA.solution : type_of% @OMA.S_mo_489067.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G
    refine ⟨@toMor G, @ofMor G, ?_, ?_, ?_, ?_⟩
    · intro x y φ p
      let q := (ofMor (toMor φ)).toFun p
      change q = φ.toFun p
      calc
        q = φ.toFun (φ.invFun q) := (φ.right_inv q).symm
        _ = φ.toFun p := congrArg φ.toFun ((invPre φ q).symm.trans ((ofMor (toMor φ)).left_inv p))
    · intro x y m
      exact Subtype.ext (leftId _ y m.property.2.symm _)
    · intro x
      rfl
    · intro x y z ψ φ
      change (φ.invFun (ψ.invFun (unitPoint G z))).val = _
      rw [← invPre φ]
      rfl
  · intro H X A S
    refine ⟨toEq, ofEq, fun _ => rfl, fun _ => rfl, fun Q => by cases Q; rfl, ?_⟩
    intro P
    cases P
    simp only [ofEq, toEq, GroupoidTorsor.mk.injEq, heq_eq_eq, true_and]
    funext t γ h
    rcases γ with ⟨x, a⟩
    change x = _ at h
    subst x
    rfl
  · intro G U u u1
    refine ⟨fun p => ⟨⟨p.val.val.2.2, p.val.property.1.trans (congrArg u p.property)⟩,
      ⟨p.val.val.2.1, p.val.property.2.symm⟩⟩,
      fun q => ⟨⟨(u1, q.2.val, q.1.val), q.1.property, q.2.property.symm⟩, rfl⟩, ?_, ?_⟩
    · intro p
      exact Subtype.ext (Subtype.ext (Prod.ext p.property.symm rfl))
    · intro q
      cases q
      rfl
  · refine ⟨split, false, true, by change (false : Bool) ≠ true; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨φ⟩
      have m := toMor φ
      exact Bool.noConfusion (m.property.1.symm.trans m.property.2)
    · refine ⟨ofMor ⟨some true, rfl, rfl⟩, unitPoint split false, ?_⟩
      intro h
      have he := congrArg Subtype.val h
      change some true = some false at he
      cases he
    · intro φ p
      apply Subtype.ext
      have h : ∀ m : Option Bool, m.isNone = true → m = none := by decide
      exact (h _ (φ.toFun p).property).trans (h _ p.property).symm
    · exact ⟨some false, some true, rfl, rfl, by change (some false : Option Bool) ≠ some true; decide⟩
    · change ∀ a b : Option Bool, a.isNone = true → b.isNone = true → a = b
      decide
    · intro t
      exact t.elim
    · rintro ⟨t, _⟩
      exact t.elim
