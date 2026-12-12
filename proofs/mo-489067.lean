import OMAStatements.S_mo_489067
import Mathlib
open OMA.S_mo_489067

theorem OMA.S_mo_489067.compEqId (G : Groupoid) (δ b : G.Mor) (y : G.Obj) (hb : b = G.id y)
    (h : G.src δ = G.tgt b) : G.comp δ b h = δ := by
  subst hb
  have hx : y = G.src δ := (G.tgt_id y).symm.trans h.symm
  subst hx
  exact G.comp_id δ

theorem OMA.S_mo_489067.idEqComp (G : Groupoid) (b p : G.Mor) (y : G.Obj) (hb : b = G.id y)
    (h : G.src b = G.tgt p) : G.comp b p h = p := by
  subst hb
  have hx : y = G.tgt p := (G.src_id y).symm.trans h
  subst hx
  exact G.id_comp p

theorem OMA.S_mo_489067.cancelR (G : Groupoid) (p m : G.Mor) (h1 : G.src p = G.tgt (G.inv m))
    (h2 : G.src (G.comp p (G.inv m) h1) = G.tgt m) : G.comp (G.comp p (G.inv m) h1) m h2 = p := by
  refine (G.comp_assoc p (G.inv m) m (G.src_inv m) h1).symm.trans ?_
  have e : ∀ (b : G.Mor) (hb : b = G.id (G.src m)) (h : G.src p = G.tgt b), G.comp p b h = p :=
    fun b hb h => OMA.S_mo_489067.compEqId G p b _ hb h
  exact e _ (G.inv_comp m) _

theorem OMA.S_mo_489067.cancelR' (G : Groupoid) (q m : G.Mor) (h1 : G.src q = G.tgt m)
    (h2 : G.src (G.comp q m h1) = G.tgt (G.inv m)) : G.comp (G.comp q m h1) (G.inv m) h2 = q := by
  refine (G.comp_assoc q m (G.inv m) (G.tgt_inv m).symm h1).symm.trans ?_
  have e : ∀ (b : G.Mor) (hb : b = G.id (G.tgt m)) (h : G.src q = G.tgt b), G.comp q b h = q :=
    fun b hb h => OMA.S_mo_489067.compEqId G q b _ hb h
  exact e _ (G.comp_inv m) _

def OMA.S_mo_489067.toMorD (G : Groupoid) {x y : G.Obj}
    (φ : TorsorIso (trivialTorsor G x) (trivialTorsor G y)) :
    { γ : G.Mor // G.src γ = x ∧ G.tgt γ = y } :=
  ⟨(φ.invFun ⟨G.id y, G.src_id y⟩).1, (φ.invFun ⟨G.id y, G.src_id y⟩).2, by
    have h := φ.g_compat (φ.invFun ⟨G.id y, G.src_id y⟩)
    have h2 : φ.toFun (φ.invFun ⟨G.id y, G.src_id y⟩) = ⟨G.id y, G.src_id y⟩ := φ.right_inv _
    exact h.symm.trans ((congrArg (fun q : (trivialTorsor G y).T => G.tgt (Subtype.val q)) h2).trans
      (G.tgt_id y))⟩

def OMA.S_mo_489067.ofMorD (G : Groupoid) {x y : G.Obj}
    (m : { γ : G.Mor // G.src γ = x ∧ G.tgt γ = y }) :
    TorsorIso (trivialTorsor G x) (trivialTorsor G y) where
  toFun p := ⟨G.comp p.1 (G.inv m.1) (p.2.trans (m.2.1.symm.trans (G.tgt_inv m.1).symm)),
    (G.src_comp _ _ _).trans ((G.src_inv m.1).trans m.2.2)⟩
  invFun q := ⟨G.comp q.1 m.1 (q.2.trans m.2.2.symm), (G.src_comp _ _ _).trans m.2.1⟩
  left_inv p := Subtype.ext (OMA.S_mo_489067.cancelR G p.1 m.1 _ _)
  right_inv q := Subtype.ext (OMA.S_mo_489067.cancelR' G q.1 m.1 _ _)
  f_compat _ := rfl
  g_compat _ := G.tgt_comp _ _ _
  act_compat p δ h := Subtype.ext (G.comp_assoc δ p.1 (G.inv m.1) _ h).symm

def OMA.S_mo_489067.toEqD (H : GroupData) (X : Type) (A : GroupAction H X) (S : Type)
    (P : GroupoidTorsor (actionGroupoid H X A) S) : EquivGroupTorsor H X A S where
  T := P.T
  f := P.f
  f_surj := P.f_surj
  g := P.g
  act t h := P.act t (P.g t, h) rfl
  f_act t h := P.f_act _ _ _
  g_equiv t h := P.g_act _ _ _
  act_one t := P.act_id t
  act_mul t h1 h2 := P.act_comp t (P.g t, h1) (P.g (P.act t (P.g t, h1) rfl), h2) rfl
    (P.g_act _ _ _)
  shear_exists t1 t2 hf := by
    obtain ⟨⟨x, k⟩, hx, he⟩ := P.shear_exists t1 t2 hf
    change x = P.g t1 at hx
    subst hx
    exact ⟨k, he⟩
  shear_unique t1 h1 h2 e := congrArg Prod.snd (P.shear_unique t1 (P.g t1, h1) (P.g t1, h2) rfl rfl e)

def OMA.S_mo_489067.ofEqD (H : GroupData) (X : Type) (A : GroupAction H X) (S : Type)
    (Q : EquivGroupTorsor H X A S) : GroupoidTorsor (actionGroupoid H X A) S where
  T := Q.T
  f := Q.f
  f_surj := Q.f_surj
  g := Q.g
  act t γ _ := Q.act t γ.2
  f_act t γ _ := Q.f_act t γ.2
  g_act t γ h := by
    have h' : γ.1 = Q.g t := h
    show Q.g (Q.act t γ.2) = A.smul γ.1 γ.2
    rw [Q.g_equiv, h']
  act_id t := Q.act_one t
  act_comp t γ δ _ _ := Q.act_mul t γ.2 δ.2
  shear_exists t1 t2 hf := by
    obtain ⟨k, hk⟩ := Q.shear_exists t1 t2 hf
    exact ⟨(Q.g t1, k), rfl, hk⟩
  shear_unique t1 γ1 γ2 h1 h2 e :=
    Prod.ext ((h1 : γ1.1 = Q.g t1).trans (h2 : γ2.1 = Q.g t1).symm) (Q.shear_unique t1 γ1.2 γ2.2 e)

def OMA.S_mo_489067.GG : Groupoid where
  Obj := Bool
  Mor := Option Bool
  src m := match m with
    | none => true
    | some _ => false
  tgt m := match m with
    | none => true
    | some _ => false
  id b := match b with
    | true => none
    | false => some false
  comp δ γ _ := match δ, γ with
    | some a, some b => some (xor b a)
    | _, _ => none
  inv m := m
  src_id b := by cases b <;> rfl
  tgt_id b := by cases b <;> rfl
  src_comp δ γ h := by
    rcases δ with _ | a <;> rcases γ with _ | b
    · rfl
    · cases h
    · cases h
    · rfl
  tgt_comp δ γ h := by
    rcases δ with _ | a <;> rcases γ with _ | b
    · rfl
    · cases h
    · cases h
    · rfl
  comp_assoc ε δ γ h1 h2 := by
    rcases ε with _ | a <;> rcases δ with _ | b <;> rcases γ with _ | c <;>
      first | rfl | (cases a <;> cases b <;> cases c <;> rfl) | cases h1 | cases h2
  id_comp γ := by
    rcases γ with _ | b
    · rfl
    · cases b <;> rfl
  comp_id γ := by
    rcases γ with _ | b
    · rfl
    · cases b <;> rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  inv_comp γ := by
    rcases γ with _ | b
    · rfl
    · cases b <;> rfl
  comp_inv γ := by
    rcases γ with _ | b
    · rfl
    · cases b <;> rfl

def OMA.S_mo_489067.swapIso :
    TorsorIso (trivialTorsor OMA.S_mo_489067.GG false) (trivialTorsor OMA.S_mo_489067.GG false) where
  toFun p := ⟨GG.comp p.1 (some true) p.2, GG.src_comp _ _ _⟩
  invFun p := ⟨GG.comp p.1 (some true) p.2, GG.src_comp _ _ _⟩
  left_inv p := by
    rcases p with ⟨_ | b, hb⟩
    · cases hb
    · apply Subtype.ext
      cases b <;> rfl
  right_inv p := by
    rcases p with ⟨_ | b, hb⟩
    · cases hb
    · apply Subtype.ext
      cases b <;> rfl
  f_compat _ := rfl
  g_compat _ := GG.tgt_comp _ _ _
  act_compat p δ h := Subtype.ext (GG.comp_assoc δ p.1 (some true) p.2 h).symm

/-- (1) A torsor isomorphism φ between trivial torsors is determined by a₀ = φ⁻¹(id_y): it is
p ↦ p ∘ a₀⁻¹ (write p = (p ∘ a₀⁻¹) ∘ a₀ and use equivariance); identities and composites follow
from the same equivariance. (2) Torsors for an action groupoid are equivariant torsors: arrows out
of g t are pairs (g t, h). (3) An arrow of the pullback groupoid with source u₁ is a G-arrow out
of u u₁ plus a target in U. (4) On Bool, Z/2 at false and the trivial group at true. -/
theorem OMA.solution : type_of% @OMA.S_mo_489067.main := by
  refine ⟨fun G => ⟨@OMA.S_mo_489067.toMorD G, @OMA.S_mo_489067.ofMorD G, ?_, ?_, ?_, ?_⟩,
    fun H X A S => ⟨OMA.S_mo_489067.toEqD H X A S, OMA.S_mo_489067.ofEqD H X A S,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩, ?_, ?_⟩
  · intro x y φ p
    have htgt := (OMA.S_mo_489067.toMorD G φ).2.2
    have ha : (φ.toFun (φ.invFun ⟨G.id y, G.src_id y⟩)).1 = G.id y :=
      congrArg Subtype.val (φ.right_inv _)
    set a0 := φ.invFun ⟨G.id y, G.src_id y⟩ with ha0
    have h1 : G.src p.1 = G.tgt (G.inv a0.1) := p.2.trans (a0.2.symm.trans (G.tgt_inv a0.1).symm)
    have hδ : G.src (G.comp p.1 (G.inv a0.1) h1) = (trivialTorsor G x).g a0 :=
      (G.src_comp _ _ _).trans (G.src_inv a0.1)
    have hp : (trivialTorsor G x).act a0 (G.comp p.1 (G.inv a0.1) h1) hδ = p :=
      Subtype.ext (OMA.S_mo_489067.cancelR G p.1 a0.1 h1 _)
    have key := φ.act_compat a0 (G.comp p.1 (G.inv a0.1) h1) hδ
    rw [hp] at key
    rw [key]
    apply Subtype.ext
    exact (OMA.S_mo_489067.compEqId G _ _ y ha _).symm
  · intro x y m
    apply Subtype.ext
    exact OMA.S_mo_489067.idEqComp G _ _ y rfl _
  · intro x
    rfl
  · intro x y z ψ φ
    have htgt := (OMA.S_mo_489067.toMorD G φ).2.2
    have ha : (φ.toFun (φ.invFun ⟨G.id y, G.src_id y⟩)).1 = G.id y :=
      congrArg Subtype.val (φ.right_inv _)
    set a0 := φ.invFun ⟨G.id y, G.src_id y⟩ with ha0
    set b0 := ψ.invFun ⟨G.id z, G.src_id z⟩ with hb0
    have h : G.src b0.1 = (trivialTorsor G x).g a0 := b0.2.trans htgt.symm
    have hthis : φ.toFun ((trivialTorsor G x).act a0 b0.1 h) = b0 :=
      (φ.act_compat a0 b0.1 h).trans (Subtype.ext (OMA.S_mo_489067.compEqId G _ _ y ha _))
    have E : φ.invFun b0 = (trivialTorsor G x).act a0 b0.1 h :=
      (congrArg φ.invFun hthis).symm.trans (φ.left_inv _)
    exact congrArg Subtype.val E
  · intro P
    rcases P with ⟨T, f, fs, g, act, fa, ga, ai, ac, se, su⟩
    have hact : (fun (t : T) (γ : X × H.carrier) (_ : γ.1 = g t) => act t (g t, γ.2) rfl) =
        act := by
      funext t γ hγ
      obtain ⟨x, k⟩ := γ
      change x = g t at hγ
      subst hγ
      rfl
    simp only [OMA.S_mo_489067.ofEqD, OMA.S_mo_489067.toEqD]
    congr 1
  · intro G U u u1
    refine ⟨fun x => ⟨⟨x.1.1.2.2, x.1.2.1.trans (congrArg u x.2)⟩, ⟨x.1.1.2.1, x.1.2.2.symm⟩⟩,
      fun y => ⟨⟨(u1, y.2.1, y.1.1), y.1.2, y.2.2.symm⟩, rfl⟩, ?_, fun _ => rfl⟩
    rintro ⟨⟨⟨a, b, γ⟩, hs, ht⟩, hx⟩
    change a = u1 at hx
    subst hx
    rfl
  · refine ⟨OMA.S_mo_489067.GG, false, true, Bool.false_ne_true, ?_, ⟨OMA.S_mo_489067.swapIso,
      ⟨some false, rfl⟩, ?_⟩, ?_, ⟨some false, some true, rfl, rfl, fun h => by cases h⟩, ?_,
      fun t1 => t1.elim, fun ⟨t, _⟩ => t.elim⟩
    · rintro ⟨φ⟩
      have h2 := φ.g_compat ⟨some false, rfl⟩
      rcases hq : φ.toFun ⟨some false, rfl⟩ with ⟨m, hm⟩
      rw [hq] at h2
      rcases m with _ | b
      · cases h2
      · cases hm
    · intro h
      have := congrArg Subtype.val h
      cases this
    · intro φ p
      apply Subtype.ext
      rcases hq : φ.toFun p with ⟨m, hm⟩
      rcases p with ⟨_ | b, hb⟩
      · rcases m with _ | c
        · rfl
        · cases hm
      · cases hb
    · intro γ1 γ2 h1 h2
      rcases γ1 with _ | a
      · rcases γ2 with _ | b
        · rfl
        · cases h2
      · cases h1
