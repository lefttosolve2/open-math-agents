import OMAStatements.S_mo_489067
import Mathlib

-- Problem: mo-489067
-- Upstream: https://mathoverflow.net/questions/489067
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.H_mo_489067
open OMA.S_mo_489067

theorem compC (G : Groupoid) {a a' b b' : G.Mor} (h : G.src a = G.tgt b) (h' : G.src a' = G.tgt b')
    (ha : a = a') (hb : b = b') : G.comp a b h = G.comp a' b' h' := by
  subst ha; subst hb; rfl

theorem compId (G : Groupoid) {a b : G.Mor} (h : G.src a = G.tgt b) (hb : b = G.id (G.src a)) :
    G.comp a b h = a := by
  subst hb; exact G.comp_id a

theorem idComp (G : Groupoid) {a b : G.Mor} (h : G.src a = G.tgt b) (ha : a = G.id (G.tgt b)) :
    G.comp a b h = b := by
  subst ha; exact G.id_comp b

theorem cancelR (G : Groupoid) {a b c : G.Mor} (h1 : G.src a = G.tgt c) (h2 : G.src b = G.tgt c)
    (e : G.comp a c h1 = G.comp b c h2) : a = b :=
  (trivialTorsor G (G.src c)).shear_unique ⟨c, rfl⟩ a b h1 h2 (Subtype.ext e)

theorem invEq (G : Groupoid) {a c : G.Mor} (h : G.src a = G.tgt c)
    (e : G.comp a c h = G.id (G.src c)) : a = G.inv c :=
  cancelR G h (G.src_inv c) (e.trans (G.inv_comp c).symm)

def isoSymm {G : Groupoid} {S : Type} {P Q : GroupoidTorsor G S} (φ : TorsorIso P Q) :
    TorsorIso Q P where
  toFun := φ.invFun
  invFun := φ.toFun
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  f_compat u := by rw [← φ.f_compat (φ.invFun u), φ.right_inv]
  g_compat u := by rw [← φ.g_compat (φ.invFun u), φ.right_inv]
  act_compat u γ h := by
    have hg : Q.g u = P.g (φ.invFun u) := by rw [← φ.g_compat (φ.invFun u), φ.right_inv]
    have key := φ.act_compat (φ.invFun u) γ (h.trans hg)
    have e : ∀ (u' : Q.T) (e : u' = u) (h1 : G.src γ = Q.g u) (h2 : G.src γ = Q.g u'),
        Q.act u γ h1 = Q.act u' γ h2 := by
      intro u' e h1 h2; subst e; rfl
    exact (congrArg φ.invFun ((e _ (φ.right_inv u) h _).trans key.symm)).trans (φ.left_inv _)

theorem factA (G : Groupoid) {x y : G.Obj} (φ : TorsorIso (trivialTorsor G x) (trivialTorsor G y))
    (p : (trivialTorsor G x).T) (h : G.src p.1 = G.tgt (φ.toFun ⟨G.id x, G.src_id x⟩).1) :
    (φ.toFun p).1 = G.comp p.1 (φ.toFun ⟨G.id x, G.src_id x⟩).1 h := by
  have hh : G.src p.1 = G.tgt (G.id x) := p.2.trans (G.tgt_id x).symm
  have hp : p = (trivialTorsor G x).act ⟨G.id x, G.src_id x⟩ p.1 hh :=
    Subtype.ext (compId G hh (congrArg G.id p.2.symm)).symm
  exact (congrArg (fun q => (φ.toFun q).1) hp).trans (congrArg Subtype.val (φ.act_compat _ _ hh))

theorem tgtD (G : Groupoid) {x y : G.Obj} (φ : TorsorIso (trivialTorsor G x) (trivialTorsor G y)) :
    G.tgt (φ.toFun ⟨G.id x, G.src_id x⟩).1 = x :=
  (φ.g_compat _).trans (G.tgt_id x)

theorem dInv (G : Groupoid) {x y : G.Obj} (φ : TorsorIso (trivialTorsor G x) (trivialTorsor G y)) :
    (φ.toFun ⟨G.id x, G.src_id x⟩).1 = G.inv ((isoSymm φ).toFun ⟨G.id y, G.src_id y⟩).1 :=
  invEq G ((φ.toFun ⟨G.id x, G.src_id x⟩).2.trans (tgtD G (isoSymm φ)).symm)
    ((factA G (isoSymm φ) (φ.toFun ⟨G.id x, G.src_id x⟩) _).symm.trans
      ((congrArg Subtype.val (φ.left_inv ⟨G.id x, G.src_id x⟩)).trans
        (congrArg G.id ((isoSymm φ).toFun ⟨G.id y, G.src_id y⟩).2.symm)))

def ofMorI (G : Groupoid) {x y : G.Obj} (m : { γ : G.Mor // G.src γ = x ∧ G.tgt γ = y }) :
    TorsorIso (trivialTorsor G x) (trivialTorsor G y) where
  toFun p := ⟨G.comp p.1 (G.inv m.1) (p.2.trans (m.2.1.symm.trans (G.tgt_inv m.1).symm)),
    (G.src_comp _ _ _).trans ((G.src_inv m.1).trans m.2.2)⟩
  invFun q := ⟨G.comp q.1 m.1 (q.2.trans m.2.2.symm), (G.src_comp _ _ _).trans m.2.1⟩
  left_inv p := Subtype.ext ((G.comp_assoc p.1 (G.inv m.1) m.1 (G.src_inv m.1)
      (p.2.trans (m.2.1.symm.trans (G.tgt_inv m.1).symm))).symm.trans
      (compId G _ ((G.inv_comp m.1).trans (congrArg G.id (m.2.1.trans p.2.symm)))))
  right_inv q := Subtype.ext ((G.comp_assoc q.1 m.1 (G.inv m.1) (G.tgt_inv m.1).symm
      (q.2.trans m.2.2.symm)).symm.trans
      (compId G _ ((G.comp_inv m.1).trans (congrArg G.id (m.2.2.trans q.2.symm)))))
  f_compat _ := rfl
  g_compat _ := G.tgt_comp _ _ _
  act_compat p δ hδ := Subtype.ext (G.comp_assoc δ p.1 (G.inv m.1)
      (p.2.trans (m.2.1.symm.trans (G.tgt_inv m.1).symm)) hδ).symm

def toMorI (G : Groupoid) {x y : G.Obj} (φ : TorsorIso (trivialTorsor G x) (trivialTorsor G y)) :
    { γ : G.Mor // G.src γ = x ∧ G.tgt γ = y } :=
  ⟨((isoSymm φ).toFun ⟨G.id y, G.src_id y⟩).1, ((isoSymm φ).toFun ⟨G.id y, G.src_id y⟩).2,
    tgtD G (isoSymm φ)⟩

theorem actP {H : GroupData} {X : Type} {A : GroupAction H X} {S : Type}
    (P : GroupoidTorsor (actionGroupoid H X A) S) (t : P.T) (a b : X) (c : H.carrier)
    (h : a = P.g t) (h' : b = P.g t) (e : a = b) :
    P.act t (a, c) h = P.act t (b, c) h' := by
  subst e; rfl

def toEqI {H : GroupData} {X : Type} {A : GroupAction H X} {S : Type}
    (P : GroupoidTorsor (actionGroupoid H X A) S) : EquivGroupTorsor H X A S where
  T := P.T
  f := P.f
  f_surj := P.f_surj
  g := P.g
  act t h := P.act t (P.g t, h) rfl
  f_act t h := P.f_act t _ _
  g_equiv t h := P.g_act t (P.g t, h) rfl
  act_one t := P.act_id t
  act_mul t h1 h2 :=
    (actP P _ _ _ h2 rfl _ (P.g_act t (P.g t, h1) rfl)).trans
      (P.act_comp t (P.g t, h1) (A.smul (P.g t) h1, h2) rfl rfl)
  shear_exists t1 t2 hf := by
    obtain ⟨γ, h, e⟩ := P.shear_exists t1 t2 hf
    exact ⟨γ.2, (actP P t1 (P.g t1) γ.1 γ.2 rfl h h.symm).trans e⟩
  shear_unique t1 h1 h2 e :=
    congrArg (fun q : X × H.carrier => q.2) (P.shear_unique t1 (P.g t1, h1) (P.g t1, h2) rfl rfl e)

def ofEqI {H : GroupData} {X : Type} {A : GroupAction H X} {S : Type}
    (Q : EquivGroupTorsor H X A S) : GroupoidTorsor (actionGroupoid H X A) S where
  T := Q.T
  f := Q.f
  f_surj := Q.f_surj
  g := Q.g
  act t γ _ := Q.act t γ.2
  f_act t γ _ := Q.f_act t γ.2
  g_act t γ h := (Q.g_equiv t γ.2).trans (congrArg (fun z => A.smul z γ.2) h.symm)
  act_id t := Q.act_one t
  act_comp t γ δ _ _ := Q.act_mul t γ.2 δ.2
  shear_exists t1 t2 hf := by
    obtain ⟨h, e⟩ := Q.shear_exists t1 t2 hf
    exact ⟨(Q.g t1, h), rfl, e⟩
  shear_unique t1 γ1 γ2 h1 h2 e :=
    Prod.ext (α := X) (β := H.carrier) (h1.trans h2.symm) (Q.shear_unique t1 _ _ e)

def sMor : Option Bool → Bool
  | none => false
  | some b => b

def sComp : Option Bool → Option Bool → Option Bool
  | none, none => some false
  | none, some _ => none
  | some _, none => none
  | some _, some c => some c

def splitG : Groupoid where
  Obj := Bool
  Mor := Option Bool
  src := sMor
  tgt := sMor
  id b := some b
  comp δ γ _ := sComp δ γ
  inv γ := γ
  src_id _ := rfl
  tgt_id _ := rfl
  src_comp δ γ h := by
    rcases δ with _ | ⟨_ | _⟩ <;> rcases γ with _ | ⟨_ | _⟩ <;>
      first | rfl | exact absurd h (by decide)
  tgt_comp δ γ h := by
    rcases δ with _ | ⟨_ | _⟩ <;> rcases γ with _ | ⟨_ | _⟩ <;>
      first | rfl | exact absurd h (by decide)
  comp_assoc ε δ γ h1 h2 := by
    rcases ε with _ | ⟨_ | _⟩ <;> rcases δ with _ | ⟨_ | _⟩ <;> rcases γ with _ | ⟨_ | _⟩ <;>
      first | rfl | exact absurd h1 (by decide)
  id_comp γ := by rcases γ with _ | ⟨_ | _⟩ <;> rfl
  comp_id γ := by rcases γ with _ | ⟨_ | _⟩ <;> rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  inv_comp γ := by rcases γ with _ | ⟨_ | _⟩ <;> rfl
  comp_inv γ := by rcases γ with _ | ⟨_ | _⟩ <;> rfl

theorem splitTrue (γ : splitG.Mor) (h : splitG.src γ = true) : γ = some true := by
  rcases γ with _ | ⟨_ | _⟩
  · exact absurd h Bool.false_ne_true
  · exact absurd h Bool.false_ne_true
  · rfl

end OMA.H_mo_489067

open OMA.S_mo_489067 OMA.H_mo_489067 in
theorem OMA.solution : type_of% @OMA.S_mo_489067.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G
    refine ⟨@fun x y φ => toMorI G φ, @fun x y m => ofMorI G m, ?_, ?_, ?_, ?_⟩
    · intro x y φ p
      have h : G.src p.1 = G.tgt (φ.toFun ⟨G.id x, G.src_id x⟩).1 := p.2.trans (tgtD G φ).symm
      apply Subtype.ext
      exact (compC G _ h rfl (dInv G φ).symm).trans (factA G φ p h).symm
    · intro x y m
      apply Subtype.ext
      exact idComp G _ (congrArg G.id m.2.2.symm)
    · intro x
      rfl
    · intro x y z ψ φ
      exact factA G (isoSymm φ) (ψ.invFun ⟨G.id z, G.src_id z⟩) _
  · intro H X A S
    refine ⟨toEqI, ofEqI, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
    intro P
    cases P with
    | mk T f fs g act fa ga ai ac se su =>
      unfold ofEqI toEqI
      congr 1
      funext t γ h
      obtain ⟨a, c⟩ := γ
      change a = g t at h
      subst h
      rfl
  · intro G U u u1
    refine ⟨fun x => ⟨⟨x.1.1.2.2, x.1.2.1.trans (congrArg u x.2)⟩, ⟨x.1.1.2.1, x.1.2.2.symm⟩⟩,
      fun y => ⟨⟨(u1, y.2.1, y.1.1), y.1.2, y.2.2.symm⟩, rfl⟩, ?_, ?_⟩
    · rintro ⟨⟨⟨a, b, c⟩, h1, h2⟩, hx⟩
      change a = u1 at hx
      subst hx
      rfl
    · rintro ⟨⟨γ, hγ⟩, ⟨u2, hu⟩⟩
      rfl
  · refine ⟨splitG, false, true, Bool.false_ne_true, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨φ⟩
      have h1 : splitG.src (φ.toFun ⟨some false, rfl⟩).1 = true := (φ.toFun _).2
      have h2 : splitG.tgt (φ.toFun ⟨some false, rfl⟩).1 = false := φ.g_compat _
      revert h1 h2
      generalize (φ.toFun ⟨some false, rfl⟩).1 = q
      rcases q with _ | ⟨_ | _⟩
      · intro h1 _; exact absurd h1 Bool.false_ne_true
      · intro h1 _; exact absurd h1 Bool.false_ne_true
      · intro _ h2; exact absurd h2.symm Bool.false_ne_true
    · refine ⟨ofMorI splitG ⟨none, rfl, rfl⟩, ⟨some false, rfl⟩, ?_⟩
      intro h
      have h' : (none : Option Bool) = some false := congrArg Subtype.val h
      cases h'
    · intro φ p
      apply Subtype.ext
      exact (splitTrue _ (φ.toFun p).2).trans (splitTrue _ p.2).symm
    · refine ⟨none, some false, rfl, rfl, ?_⟩
      intro h
      have h' : (none : Option Bool) = some false := h
      cases h'
    · intro γ1 γ2 h1 h2
      exact (splitTrue _ h1).trans (splitTrue _ h2).symm
    · intro t1
      exact t1.elim
    · rintro ⟨t, _⟩
      exact t.elim
