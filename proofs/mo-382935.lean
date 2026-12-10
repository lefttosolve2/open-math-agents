import OMAStatements.S_mo_382935
import Mathlib.Logic.Equiv.List

open OMA.S_mo_382935

namespace OMA.P_mo_382935

variable (C : CCC) {U W Z : C.Obj}

lemma pair_comp {A B D : C.Obj} (f : C.Hom D A) (g : C.Hom D B) (h : C.Hom W D) :
    C.comp (C.pair f g) h = C.pair (C.comp f h) (C.comp g h) := by
  rw [← C.pair_eta (C.comp (C.pair f g) h)]
  simp only [← C.comp_assoc, C.fst_pair, C.snd_pair]

def ev (f : C.Hom W (C.exp U U)) (g : C.Hom W U) : C.Hom W U :=
  C.comp (C.eval U U) (C.pair f g)

def ap (φ : C.Hom U (C.exp U U)) (f g : C.Hom W U) : C.Hom W U :=
  ev C (C.comp φ f) g

lemma ap_comp (φ : C.Hom U (C.exp U U)) (f g : C.Hom Z U) (h : C.Hom W Z) :
    C.comp (ap C φ f g) h = ap C φ (C.comp f h) (C.comp g h) := by
  simp only [ap, ev, C.comp_assoc, pair_comp]

lemma beta (f : C.Hom (C.prod Z U) U) (a : C.Hom W Z) (b : C.Hom W U) :
    ev C (C.comp (C.curry f) a) b = C.comp f (C.pair a b) := by
  calc
    _ = C.comp (C.comp (C.eval U U) (C.pair (C.comp (C.curry f) C.fst) C.snd)) (C.pair a b) := by
      simp only [ev, C.comp_assoc, pair_comp, ← C.comp_assoc (C.curry f), C.fst_pair, C.snd_pair]
    _ = _ := by rw [C.eval_curry]

lemma rep (φ : C.Hom U (C.exp U U)) (h : PointSurjective C φ) (f : C.Hom U U) :
    ∃ c : C.Pt U, Represents C φ c f := by
  obtain ⟨c,hc⟩ := h (C.curry (C.comp f (C.snd : C.Hom (C.prod C.term U) U)))
  refine ⟨c, fun x => ?_⟩
  change ev C (C.comp φ c) x = _
  rw [hc, ← C.comp_id (C.curry _), beta, C.comp_assoc, C.snd_pair]

lemma const_rep (φ : C.Hom U (C.exp U U)) (h : PointSurjective C φ) (a : C.Pt U) :
    ∃ c : C.Pt U, ∀ x : C.Pt U, app C φ c x = a := by
  obtain ⟨c,hc⟩ := rep C φ h (C.comp a (C.toTerm U))
  refine ⟨c, fun x => ?_⟩
  rw [hc x, C.comp_assoc, C.toTerm_uniq (C.comp (C.toTerm U) x),
    ← C.toTerm_uniq (C.id C.term), C.comp_id]

lemma comb (φ : C.Hom U (C.exp U U)) (h : PointSurjective C φ) :
    (∃ I : C.Pt U, ∀ x : C.Pt U, app C φ I x = x) ∧
    (∃ M : C.Pt U, ∀ x : C.Pt U, app C φ M x = app C φ x x) ∧
    (∃ F : C.Pt U, ∀ x y : C.Pt U, app C φ (app C φ F x) y = y) ∧
    (∀ a : C.Pt U, ∃ c : C.Pt U, ∀ x : C.Pt U, app C φ c x = a) ∧
    (∀ a b : C.Pt U, ∃ c : C.Pt U, ∀ x : C.Pt U, app C φ c x = app C φ a (app C φ b x)) := by
  obtain ⟨i,hi⟩ := rep C φ h (C.id U)
  have hi' (x : C.Pt U) : app C φ i x = x := (hi x).trans (C.id_comp x)
  obtain ⟨m,hm⟩ := rep C φ h (ap C φ (C.id U) (C.id U))
  obtain ⟨f,hf⟩ := const_rep C φ h i
  refine ⟨⟨i,hi'⟩, ⟨m,fun x => ?_⟩, ⟨f,fun x y => by rw [hf x,hi' y]⟩, const_rep C φ h, ?_⟩
  · rw [hm x, ap_comp, C.id_comp]
    rfl
  · intro a b
    obtain ⟨c,hc⟩ := rep C φ h (ap C φ (C.comp a (C.toTerm U)) (ap C φ (C.comp b (C.toTerm U)) (C.id U)))
    refine ⟨c,fun x => ?_⟩
    rw [hc x]
    simp only [ap_comp, C.id_comp, C.comp_assoc, C.toTerm_uniq (C.comp (C.toTerm U) x),
      ← C.toTerm_uniq (C.id C.term), C.comp_id]
    rfl

lemma fixed (φ : C.Hom U (C.exp U U)) (h : PointSurjective C φ) :
    (∀ g : C.Hom U U, ∃ x : C.Pt U, C.comp g x = x) := by
  intro g
  obtain ⟨c,hc⟩ := rep C φ h (C.comp g (ap C φ (C.id U) (C.id U)))
  refine ⟨app C φ c c, ?_⟩
  have he := hc c
  rw [C.comp_assoc, ap_comp, C.id_comp] at he
  exact he.symm

def lam (r : C.Hom (C.exp U U) U) (f : C.Hom (C.prod W U) U) : C.Hom W U :=
  C.comp r (C.curry f)

lemma lam_beta (φ : C.Hom U (C.exp U U)) (r : C.Hom (C.exp U U) U)
    (hr : C.comp φ r = C.id _) (f : C.Hom (C.prod Z U) U) (a : C.Hom W Z) (b : C.Hom W U) :
    ap C φ (C.comp (lam C r f) a) b = C.comp f (C.pair a b) := by
  simp only [ap, lam, ← C.comp_assoc, hr, C.id_comp]
  exact beta C f a b

lemma section_comb (φ : C.Hom U (C.exp U U)) (h : HasSection C φ) :
    PointSurjective C φ ∧ IsCombinatoryAlgebra C φ := by
  obtain ⟨r,hr⟩ := h
  have hs : PointSurjective C φ := fun p => ⟨C.comp r p, by rw [← C.comp_assoc,hr,C.id_comp]⟩
  let t : C.Hom (C.prod (C.prod U U) U) U :=
    ap C φ (ap C φ (C.comp C.fst C.fst) C.snd) (ap C φ (C.comp C.snd C.fst) C.snd)
  obtain ⟨k,hk⟩ := rep C φ hs (lam C r (C.fst : C.Hom (C.prod U U) U))
  obtain ⟨s,hs'⟩ := rep C φ hs (lam C r (lam C r t))
  refine ⟨hs,⟨k,fun x y => ?_⟩,⟨s,fun x y z => ?_⟩⟩
  · rw [hk x]
    change ap C φ (C.comp (lam C r C.fst) x) y = _
    rw [lam_beta C φ r hr,C.fst_pair]
  · rw [hs' x]
    change ap C φ (ap C φ (C.comp (lam C r (lam C r t)) x) y) z = _
    rw [lam_beta C φ r hr,lam_beta C φ r hr]
    simp only [t, ap_comp, C.comp_assoc, C.fst_pair, C.snd_pair]
    rfl

lemma hom_ext {X Y : EquivPreord} {f g : EquivScottHom X Y}
    (h : ∀ S y, (f.fn S).mem y ↔ (g.fn S).mem y) : f = g := by
  cases f; cases g; congr
  funext S
  rename_i ffn _ _ gfn _ _
  cases hf : ffn S
  cases hg : gfn S
  congr
  funext y
  exact propext (by simpa only [hf,hg] using h S y)

def relmap {X Y : EquivPreord} (R : X.Carrier → Y.Carrier → Prop)
    (up : ∀ x y z, Y.le y z → R x y → R x z)
    (eqv : ∀ x y, R (X.act x) y ↔ R x (Y.act y)) : EquivScottHom X Y where
  fn S := ⟨fun y => ∃ x, S.mem x ∧ R x y, fun y z h ⟨x,hx,hr⟩ => ⟨x,hx,up x y z h hr⟩⟩
  scott S y := by
    constructor
    · rintro ⟨x,hx,hr⟩
      exact ⟨[x],by simpa using hx, x, ⟨x,by simp,X.le_refl x⟩,hr⟩
    · rintro ⟨l,hl,x,⟨a,ha,hax⟩,hr⟩
      exact ⟨x,S.up a x hax (hl a ha),hr⟩
  equiv S y := by
    constructor
    · rintro ⟨x,hx,hr⟩
      exact ⟨X.act x,hx,(eqv (X.act x) y).mp (by rw [X.act_inv]; exact hr)⟩
    · rintro ⟨x,hx,hr⟩
      exact ⟨X.act x,by change S.mem (X.act (X.act x)); rw [X.act_inv]; exact hx,(eqv x y).mpr hr⟩

def point {X : EquivPreord} (P : UpSet X) (h : ∀ x, P.mem x ↔ P.mem (X.act x)) :
    EquivScottHom eqTerm X where
  fn _ := P
  scott _ y := ⟨fun hy => ⟨[],by simp,hy⟩,fun ⟨_,_,hy⟩ => hy⟩
  equiv _ := h

lemma two (X : EquivPreord) (x : X.Carrier) : ∃ a b : EquivScottCCC.Pt X, a ≠ b := by
  let a := point (X := X) ⟨fun _ => True,fun _ _ _ _ => trivial⟩ (fun _ => Iff.rfl)
  let b := point (X := X) ⟨fun _ => False,fun _ _ _ h => h⟩ (fun _ => Iff.rfl)
  refine ⟨a,b,fun h => ?_⟩
  have he := congrArg (fun k : EquivScottHom eqTerm X => (k.fn (upClose eqTerm [])).mem x) h
  exact Eq.mp he trivial

abbrev ER := eqExp uReflObj uReflObj
abbrev ES := eqExp uSepObj uSepObj
def code (p : List Nat × Nat) : Nat := Encodable.encode p

lemma code_inj {p q : List Nat × Nat} (h : code p = code q) : p = q := Encodable.encode_injective h

lemma refl_witness : ∃ φ : EquivScottCCC.Hom uReflObj ER, HasSection EquivScottCCC φ := by
  let φ := relmap (X := uReflObj) (Y := ER) (fun n y => ∃ p : ER.Carrier, n = code p ∧ ER.le p y)
    (fun _ y z hyz ⟨p,hp,hy⟩ => ⟨p,hp,ER.le_trans p y z hy hyz⟩)
    (by
      intro n y
      have hh : ER.act y = y := by cases y; simp [ER,eqExp,uReflObj,id]
      change (∃ p : ER.Carrier, n = code p ∧ ER.le p y) ↔ (∃ p : ER.Carrier, n = code p ∧ ER.le p (ER.act y))
      rw [hh])
  let r := relmap (X := ER) (Y := uReflObj) (fun p n => n = code p)
    (by intro _ _ _ h hn; exact h.symm.trans hn)
    (by
      intro p n
      have hh : ER.act p = p := by cases p; simp [ER,eqExp,uReflObj,id]
      change n = code (ER.act p) ↔ n = code p
      rw [hh])
  refine ⟨φ,r,?_⟩
  apply hom_ext
  intro S y
  change (∃ n, (∃ p : ER.Carrier, S.mem p ∧ n = code p) ∧ ∃ p : ER.Carrier, n = code p ∧ ER.le p y) ↔ S.mem y
  constructor
  · rintro ⟨n,⟨p,hp,hpn⟩,q,hqn,hqy⟩
    have e : p = q := code_inj (hpn.symm.trans hqn)
    exact S.up p y (e ▸ hqy) hp
  · intro hy
    exact ⟨code y,⟨y,hy,rfl⟩,y,rfl,ER.le_refl y⟩

lemma div_flip (n : Nat) : flip01 n / 2 = n / 2 := by unfold flip01; split <;> omega

def sepRel (n : Nat) (y : ES.Carrier) : Prop :=
  ∃ p : ES.Carrier, n / 2 = code p ∧ (ES.le p y ∨ ES.le (ES.act p) y)

lemma sepRel_act (n : Nat) (y : ES.Carrier) : sepRel n y ↔ sepRel n (ES.act y) := by
  have h (a b : ES.Carrier) (hab : ES.le a b) := ES.act_mono a b hab
  constructor
  · rintro ⟨p,hp,hq | hq⟩
    · exact ⟨p,hp,Or.inr (h _ _ hq)⟩
    · have hh := h _ _ hq
      rw [ES.act_inv] at hh
      exact ⟨p,hp,Or.inl hh⟩
  · rintro ⟨p,hp,hq | hq⟩
    · have hh := h _ _ hq
      rw [ES.act_inv] at hh
      exact ⟨p,hp,Or.inr hh⟩
    · have hh := h _ _ hq
      rw [ES.act_inv, ES.act_inv] at hh
      exact ⟨p,hp,Or.inl hh⟩

def sepPhi : EquivScottHom uSepObj ES :=
  relmap (X := uSepObj) (Y := ES) sepRel
    (fun _ y z hyz ⟨p,hp,hq⟩ => ⟨p,hp,hq.imp (fun h => ES.le_trans _ _ _ h hyz) (fun h => ES.le_trans _ _ _ h hyz)⟩)
    (by intro n y; change sepRel (flip01 n) y ↔ sepRel n (ES.act y)
        change Nat at n
        unfold sepRel
        rw [div_flip n]
        exact sepRel_act n y)

lemma sep_witness : ∃ φ : EquivScottCCC.Hom uSepObj ES,
    PointSurjective EquivScottCCC φ ∧ ¬ HasSection EquivScottCCC φ := by
  refine ⟨sepPhi, ?_, ?_⟩
  · intro P
    change EquivScottHom eqTerm ES at P
    let S := (P.fn (upClose eqTerm []))
    have inv (p : ES.Carrier) : S.mem p ↔ S.mem (ES.act p) := by
      have he : actUp eqTerm (upClose eqTerm []) = upClose eqTerm [] := by
        rfl
      simpa only [he] using P.equiv (upClose eqTerm []) p
    let T : UpSet uSepObj := ⟨fun (n : Nat) => ∃ p : ES.Carrier, n / 2 = code p ∧ S.mem p,
      by intro n m h hn; cases h; exact hn⟩
    let a := point T (by intro n; change Nat at n; change (∃ p : ES.Carrier, n / 2 = code p ∧ S.mem p) ↔
      (∃ p : ES.Carrier, flip01 n / 2 = code p ∧ S.mem p); exact exists_congr (fun p => and_congr_left (fun _ => (congrArg (fun k => k = code p) (div_flip (n : Nat))).symm.to_iff)))
    refine ⟨a,hom_ext (fun V y => ?_)⟩
    have hv : V = upClose eqTerm [] := by
      cases V; congr; funext e; exact e.elim
    subst V
    change (∃ n, (∃ p : ES.Carrier, n / 2 = code p ∧ S.mem p) ∧ sepRel n y) ↔ S.mem y
    constructor
    · rintro ⟨n,⟨p,hp,hm⟩,q,hq,hqy | hqy⟩
      · have e : p = q := code_inj (hp.symm.trans hq)
        exact S.up q y hqy (e ▸ hm)
      · have e : p = q := code_inj (hp.symm.trans hq)
        exact S.up (ES.act q) y hqy ((inv q).mp (e ▸ hm))
    · intro hy
      exact ⟨2 * code y,⟨y,by omega,hy⟩,y,by omega,Or.inl (ES.le_refl y)⟩
  · rintro ⟨r,hr⟩
    let S := upClose ES [([], (0 : Nat))]
    have h (y : ES.Carrier) : (sepPhi.fn (r.fn S)).mem y ↔ (sepPhi.fn (r.fn S)).mem (ES.act y) :=
      ⟨fun ⟨n,hn,hy⟩ => ⟨n,hn,(sepRel_act n y).mp hy⟩,fun ⟨n,hn,hy⟩ => ⟨n,hn,(sepRel_act n y).mpr hy⟩⟩
    have he : sepPhi.fn (r.fn S) = S := congrArg (fun k : EquivScottHom ES ES => k.fn S) hr
    rw [he] at h
    have hh : S.mem ([], (0 : Nat)) := ⟨([], (0 : Nat)),List.mem_singleton.mpr rfl,ES.le_refl _⟩
    have hn := (h ([], (0 : Nat))).mp hh
    rcases hn with ⟨p,hp,hord⟩
    have hp' : p = ([], (0 : Nat)) := List.mem_singleton.mp hp
    subst p
    have bad : (0 : Nat) = flip01 0 := hord.2
    simp [flip01] at bad

end OMA.P_mo_382935

open OMA.P_mo_382935

theorem OMA.solution : type_of% @OMA.S_mo_382935.main := by
  refine ⟨rep,comb,?_,section_comb,⟨two uReflObj (0 : Nat),refl_witness⟩,⟨two uSepObj (0 : Nat),sep_witness⟩,?_⟩
  · intro C U φ h
    refine ⟨fixed C φ h, fun a => ?_⟩
    obtain ⟨x,hx⟩ := fixed C φ h (ap C φ (C.comp a (C.toTerm U)) (C.id U))
    refine ⟨x,?_⟩
    simp only [ap_comp, C.id_comp, C.comp_assoc, C.toTerm_uniq (C.comp (C.toTerm U) x),
      ← C.toTerm_uniq (C.id C.term), C.comp_id] at hx
    exact hx
  · intro φ h
    obtain ⟨x,hx⟩ := fixed SetCCC φ h (Bool.not)
    have e : Bool.not (x PUnit.unit) = x PUnit.unit := congrFun hx PUnit.unit
    cases x PUnit.unit <;> simp_all
