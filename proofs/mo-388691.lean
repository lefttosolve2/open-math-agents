import OMAStatements.S_mo_388691
import Mathlib

open OMA.S_mo_388691

namespace OMA.P_mo_388691

theorem homext {S : Pomonoid} {X Y : PoAct S} (f g : PoActHom X Y)
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

structure Semi (S T : Pomonoid) where
  f : S.Carrier → T.Carrier
  mul : ∀ x y, f (S.mul x y) = T.mul (f x) (f y)
  le : ∀ {x y}, S.le x y → T.le (f x) (f y)

def pullObj {S T : Pomonoid} (f : Semi S T) (X : PoAct T) : PoAct S where
  Carrier := {x : X.Carrier // X.act x (f.f S.one) = x}
  le x y := X.le x.val y.val
  act x s := ⟨X.act x.val (f.f s), by rw [X.act_mul, ← f.mul, S.mul_one]⟩
  le_refl x := X.le_refl x.val
  le_trans := X.le_trans
  le_antisymm h k := Subtype.ext (X.le_antisymm h k)
  act_one x := Subtype.ext x.property
  act_mul x s t := Subtype.ext (by change X.act (X.act x.val (f.f s)) (f.f t) = X.act x.val (f.f (S.mul s t)); rw [X.act_mul, f.mul])
  act_le h k := X.act_le h (f.le k)

def pull {S T : Pomonoid} (f : Semi S T) : PoActFunctor T S where
  obj := pullObj f
  map h := {
    toFun := fun x => ⟨h.toFun x.val, by rw [← h.map_act, x.property]⟩
    map_le := h.map_le
    map_act := fun x s => Subtype.ext (h.map_act x.val (f.f s)) }
  map_id X := by apply homext; intro x; rfl
  map_comp g h := by apply homext; intro x; rfl

def twiceIso {S T : Pomonoid} (g : Semi T S) (f : Semi S T)
    (a b : S.Carrier) (hab : S.mul a b = S.one)
    (hgf : ∀ s, g.f (f.f s) = S.mul (S.mul b s) a)
    (X : PoAct S) : PoActIso X ((pull f).obj ((pull g).obj X)) := by
  have ha : S.mul a (g.f T.one) = a := by
    have h := g.mul (f.f S.one) T.one
    rw [T.mul_one, hgf, S.mul_one] at h
    calc
      S.mul a (g.f T.one) =
          S.mul (S.mul a (S.mul b a)) (g.f T.one) := by rw [← S.mul_assoc a b, hab, S.one_mul]
      _ = a := by rw [S.mul_assoc, ← h, ← S.mul_assoc, hab, S.one_mul]
  have hx : ∀ x : X.Carrier, X.act (X.act x a) (g.f (f.f S.one)) = X.act x a := by
    intro x; rw [X.act_mul, hgf, S.mul_one, ← S.mul_assoc, hab, S.one_mul]
  have hy : ∀ y : ((pull f).obj ((pull g).obj X)).Carrier,
      X.act y.val.val (S.mul b a) = y.val.val := by
    intro y
    have h := congrArg Subtype.val y.property
    change X.act y.val.val (g.f (f.f S.one)) = y.val.val at h
    simpa only [hgf, S.mul_one] using h
  refine {
    hom := { toFun := fun x => ⟨⟨X.act x a, by rw [X.act_mul, ha]⟩, Subtype.ext (hx x)⟩,
             map_le := fun h => X.act_le h (S.le_refl a),
             map_act := ?_ }
    inv := { toFun := fun y => X.act y.val.val b,
             map_le := fun h => X.act_le h (S.le_refl b),
             map_act := ?_ }
    inv_hom := ?_
    hom_inv := ?_ }
  · intro x s; apply Subtype.ext; apply Subtype.ext
    change X.act (X.act x s) a = X.act (X.act x a) (g.f (f.f s))
    rw [X.act_mul, X.act_mul, hgf, ← S.mul_assoc a, ← S.mul_assoc a, hab, S.one_mul]
  · intro y s
    change X.act (X.act y.val.val (g.f (f.f s))) b = X.act (X.act y.val.val b) s
    rw [X.act_mul, X.act_mul, hgf, S.mul_assoc, hab, S.mul_one]
  · apply homext; intro x; change X.act (X.act x a) b = x
    rw [X.act_mul, hab, X.act_one]
  · apply homext; intro y; apply Subtype.ext; apply Subtype.ext
    exact (X.act_mul _ _ _).trans (hy y)

def equivOfSemi {S T : Pomonoid} (g : Semi T S) (f : Semi S T)
    (a b : S.Carrier) (c d : T.Carrier)
    (hab : S.mul a b = S.one) (hcd : T.mul c d = T.one)
    (hgf : ∀ s, g.f (f.f s) = S.mul (S.mul b s) a)
    (hfg : ∀ t, f.f (g.f t) = T.mul (T.mul d t) c) : PoActEquiv S T where
  toFun := pull g
  invFun := pull f
  unit X := twiceIso g f a b hab hgf X
  unit_nat h := by
    apply homext; intro x; apply Subtype.ext; apply Subtype.ext
    exact (h.map_act x a).symm
  counit Y := { hom := (twiceIso f g c d hcd hfg Y).inv,
                inv := (twiceIso f g c d hcd hfg Y).hom,
                inv_hom := (twiceIso f g c d hcd hfg Y).hom_inv,
                hom_inv := (twiceIso f g c d hcd hfg Y).inv_hom }
  counit_nat h := by
    apply homext; intro x
    exact (h.map_act x.val.val d).symm

def cornerEquiv (S T : Pomonoid) (m : MoritaIdempotent S)
    (I : PomonoidIso T (cornerPomonoid S m.e m.idem)) : PoActEquiv S T := by
  let K := cornerPomonoid S m.e m.idem
  let a := S.mul m.u m.e
  let b := S.mul m.e m.v
  have ae : S.mul a m.e = a := by dsimp [a]; rw [S.mul_assoc, m.idem]
  have eb : S.mul m.e b = b := by dsimp [b]; rw [← S.mul_assoc, m.idem]
  have ab : S.mul a b = S.one := by dsimp [a,b]; rw [← S.mul_assoc, S.mul_assoc m.u, m.idem, m.full]
  let k (s : S.Carrier) : K.Carrier := ⟨S.mul (S.mul b s) a,
    by rw [← S.mul_assoc m.e (S.mul b s) a, ← S.mul_assoc m.e b s, eb], by rw [S.mul_assoc, ae]⟩
  let g : Semi T S := ⟨fun t => (I.toHom.toFun t).val,
    fun x y => congrArg Subtype.val (I.toHom.map_mul x y), I.toHom.map_le⟩
  let f : Semi S T := ⟨fun s => I.invHom.toFun (k s),
    by intro x y; rw [← I.invHom.map_mul]; congr 1; apply Subtype.ext
       change S.mul (S.mul b (S.mul x y)) a = S.mul (S.mul (S.mul b x) a) (S.mul (S.mul b y) a)
       simp only [S.mul_assoc]; rw [← S.mul_assoc a b, ab, S.one_mul],
    fun h => I.invHom.map_le (S.mul_le_mul (S.mul_le_mul (S.le_refl b) h) (S.le_refl a))⟩
  let c : K.Carrier := ⟨S.mul m.e a, by rw [← S.mul_assoc, m.idem], by rw [S.mul_assoc, ae]⟩
  let d : K.Carrier := ⟨S.mul b m.e, by rw [← S.mul_assoc, eb], by rw [S.mul_assoc, m.idem]⟩
  apply equivOfSemi g f a b (I.invHom.toFun c) (I.invHom.toFun d) ab
  · rw [← I.invHom.map_mul, ← I.invHom.map_one]; congr 1; apply Subtype.ext
    change S.mul (S.mul m.e a) (S.mul b m.e) = m.e
    rw [S.mul_assoc, ← S.mul_assoc a b, ab, S.one_mul, m.idem]
  · intro s; exact congrArg Subtype.val (I.right_inv (k s))
  · intro t; change I.invHom.toFun (k (I.toHom.toFun t).val) = _
    calc
      _ = I.invHom.toFun (K.mul (K.mul d (I.toHom.toFun t)) c) := ?_
      _ = _ := by rw [I.invHom.map_mul, I.invHom.map_mul, I.left_inv]
    congr 1; apply Subtype.ext
    change S.mul (S.mul b (I.toHom.toFun t).val) a =
      S.mul (S.mul (S.mul b m.e) (I.toHom.toFun t).val) (S.mul m.e a)
    rw [S.mul_assoc b m.e, (I.toHom.toFun t).property.1, ← S.mul_assoc (S.mul b _) m.e a, S.mul_assoc b _ m.e, (I.toHom.toFun t).property.2]

def idIso (S : Pomonoid) : PomonoidIso S S :=
  ⟨⟨id, rfl, fun _ _ => rfl, id⟩, ⟨id, rfl, fun _ _ => rfl, id⟩, fun _ => rfl, fun _ => rfl⟩

theorem context (S T : Pomonoid) (C : SurjectiveMoritaContext S T) :
    ∃ m : MoritaIdempotent S, Nonempty (PomonoidIso T (cornerPomonoid S m.e m.idem)) ∧ Nonempty (PoActEquiv S T) := by
  let e := C.mu C.q0 C.p0
  have pe : C.rActP C.p0 e = C.p0 := by rw [← C.assoc_P, C.tau_surj, C.lActP_one]
  have ee : S.mul e e = e := by rw [← C.mu_rAct, pe]
  let m : MoritaIdempotent S := ⟨e, C.mu C.q1 C.p0, C.mu C.q0 C.p1, ee, by
    rw [← C.mu_rAct, pe, ← C.mu_rAct, ← C.assoc_P, C.tau_surj, C.lActP_one, C.mu_surj]⟩
  let K := cornerPomonoid S e ee
  let i (t : T.Carrier) := C.mu (C.rActQ C.q0 t) C.p0
  let j (s : S.Carrier) := C.tau (C.rActP C.p0 s) C.q0
  have imul (t t' : T.Carrier) : i (T.mul t t') = S.mul (i t) (i t') := by
    dsimp [i]; rw [← C.rActQ_mul, C.mu_bal, ← C.mu_rAct, ← C.assoc_P, C.tau_rAct, C.tau_surj, T.one_mul]
  have ione : i T.one = e := by dsimp [i,e]; rw [C.rActQ_one]
  have ji (t : T.Carrier) : j (i t) = t := by
    dsimp [i,j]; rw [← C.assoc_P, C.tau_rAct, C.tau_surj, T.one_mul, C.tau_lAct, C.tau_surj, T.mul_one]
  have ij (s : S.Carrier) : i (j s) = S.mul (S.mul e s) e := by
    dsimp [i,j,e]; rw [C.mu_bal, C.assoc_P, C.mu_rAct, C.mu_rAct]
  let ih : PomonoidHom T K := ⟨fun t => ⟨i t, by rw [← ione, ← imul, T.one_mul], by rw [← ione, ← imul, T.mul_one]⟩,
    Subtype.ext ione, fun x y => Subtype.ext (imul x y),
    fun h => C.mu_le (C.rActQ_le (C.leQ_refl _) h) (C.leP_refl _)⟩
  have hir (s : K.Carrier) : ih.toFun (j s.val) = s := Subtype.ext (by change i (j s.val) = s.val; rw [ij, s.property.1, s.property.2])
  have hinj : Function.Injective ih.toFun := by
    intro x y h
    have h' := congrArg (fun s : K.Carrier => j s.val) h
    simpa only [ih, ji] using h'
  let I : PomonoidIso T K := ⟨ih, ⟨fun s => j s.val,
    by apply hinj; rw [hir, ih.map_one],
    by intro x y; apply hinj; rw [hir, ih.map_mul, hir, hir],
    fun h => C.tau_le (C.rActP_le (C.leP_refl _) h) (C.leQ_refl _)⟩,
    ji, hir⟩
  exact ⟨m, ⟨I⟩, ⟨cornerEquiv S T m I⟩⟩

def natMon : Pomonoid where
  Carrier := ℕ →o ℕ
  one := OrderHom.id
  mul f g := f.comp g
  le := fun f g => ∀ n, f n ≤ g n
  one_mul f := by ext n; rfl
  mul_one f := by ext n; rfl
  mul_assoc f g h := by ext n; rfl
  le_refl f n := le_rfl
  le_trans h k n := (h n).trans (k n)
  le_antisymm h k := by ext n; exact le_antisymm (h n) (k n)
  mul_le_mul h k n := (h _).trans (by apply OrderHom.monotone; exact k n)

def upNat : natMon.Carrier := ⟨fun n => 2*n, by intro x y h; change 2*x ≤ 2*y; omega⟩
def downNat : natMon.Carrier := ⟨fun n => n/2, by intro x y h; change x/2 ≤ y/2; omega⟩
def natIdem : MoritaIdempotent natMon := by
  have h : natMon.mul downNat upNat = natMon.one := by
    change downNat.comp upNat = OrderHom.id
    ext n; change 2*n/2 = n; omega
  exact ⟨natMon.mul upNat downNat, downNat, upNat,
    by rw [natMon.mul_assoc, ← natMon.mul_assoc downNat, h, natMon.one_mul],
    by rw [← natMon.mul_assoc downNat, h, natMon.one_mul, h]⟩

def boolMon : Pomonoid :=
  ⟨Bool, true, (· && ·), Eq, by decide, by decide, by decide, fun _ => rfl,
    Eq.trans, fun h _ => h, fun h k => by rw [h,k]⟩

def regular (S : Pomonoid) : PoAct S :=
  ⟨S.Carrier, S.le, S.mul, S.le_refl, S.le_trans, S.le_antisymm, S.mul_one, S.mul_assoc, S.mul_le_mul⟩

theorem eqOnOne (S : Pomonoid) (f g : PoActHom (regular S) (regular S))
    (h : f.toFun S.one = g.toFun S.one) : f = g := by
  apply homext; intro x
  have hf := f.map_act S.one x
  have hg := g.map_act S.one x
  change f.toFun (S.mul S.one x) = S.mul (f.toFun S.one) x at hf
  change g.toFun (S.mul S.one x) = S.mul (g.toFun S.one) x at hg
  exact (congrArg f.toFun (S.one_mul x).symm).trans (hf.trans ((congrArg (fun a => S.mul a x) h).trans (hg.symm.trans (congrArg g.toFun (S.one_mul x)))))

theorem isoPoint {S : Pomonoid} {X Y : PoAct S} (I : PoActIso X Y) (x : X.Carrier) :
    I.inv.toFun (I.hom.toFun x) = x :=
  congrArg (fun f : PoActHom X X => f.toFun x) I.inv_hom

theorem isoPoint' {S : Pomonoid} {X Y : PoAct S} (I : PoActIso X Y) (y : Y.Carrier) :
    I.hom.toFun (I.inv.toFun y) = y :=
  congrArg (fun f : PoActHom Y Y => f.toFun y) I.hom_inv

theorem notEquiv : ¬ Nonempty (PoActEquiv boolMon (cornerPomonoid boolMon false rfl)) := by
  rintro ⟨E⟩
  let X := regular boolMon
  let Y := E.toFun.obj X
  let I := E.unit X
  let J := E.counit Y
  have ff : Function.Injective (fun f : PoActHom X X => E.toFun.map f) := by
    intro f g h; apply homext; intro x
    have H := (E.unit_nat f).trans ((congrArg (fun k : PoActHom Y Y => poActComp (E.invFun.map k) I.hom) h).trans (E.unit_nat g).symm)
    have hh := congrArg (fun k : PoActHom X (E.invFun.obj Y) => I.inv.toFun (k.toFun x)) H
    change I.inv.toFun (I.hom.toFun (f.toFun x)) = I.inv.toFun (I.hom.toFun (g.toFun x)) at hh
    simpa only [isoPoint] using hh
  have gg : Function.Injective (fun f : PoActHom Y Y => E.invFun.map f) := by
    intro f g h; apply homext; intro y
    have H := (E.counit_nat f).symm.trans ((congrArg (fun k : PoActHom (E.invFun.obj Y) (E.invFun.obj Y) => poActComp J.hom (E.toFun.map k)) h).trans (E.counit_nat g))
    have hh := congrArg (fun k : PoActHom (E.toFun.obj (E.invFun.obj Y)) Y => k.toFun (J.inv.toFun y)) H
    change f.toFun (J.hom.toFun (J.inv.toFun y)) = g.toFun (J.hom.toFun (J.inv.toFun y)) at hh
    simpa only [isoPoint'] using hh
  let z : PoActHom X X := ⟨fun _ => false, fun _ => rfl, by intro x s; rfl⟩
  have hh : E.toFun.map z ≠ E.toFun.map (poActId X) := by
    intro h; have H := congrArg (fun f : PoActHom X X => f.toFun true) (ff h)
    exact Bool.noConfusion H
  have hY : ∃ a b : Y.Carrier, a ≠ b := by
    by_contra h; push_neg at h
    apply hh; apply homext; intro y; apply h
  obtain ⟨a,b,hab⟩ := hY
  have onlyOne (s : (cornerPomonoid boolMon false rfl).Carrier) :
      s = (cornerPomonoid boolMon false rfl).one := by
    apply Subtype.ext
    exact s.property.1.symm
  let const (a : Y.Carrier) : PoActHom Y Y :=
    ⟨fun _ => a, fun _ => Y.le_refl a, fun _ s => by rw [onlyOne s, Y.act_one]⟩
  let inject (f : PoActHom Y Y) := poActComp I.inv (poActComp (E.invFun.map f) I.hom)
  have hi : Function.Injective inject := by
    intro f g h
    apply gg; apply homext; intro y
    have hh := congrArg (fun k : PoActHom X X => I.hom.toFun (k.toFun (I.inv.toFun y))) h
    change I.hom.toFun (I.inv.toFun ((E.invFun.map f).toFun (I.hom.toFun (I.inv.toFun y)))) =
      I.hom.toFun (I.inv.toFun ((E.invFun.map g).toFun (I.hom.toFun (I.inv.toFun y)))) at hh
    simpa only [isoPoint'] using hh
  have hn (f g : PoActHom Y Y) (h : f ≠ g) : (inject f).toFun true ≠ (inject g).toFun true :=
    fun he => h (hi (eqOnOne boolMon _ _ he))
  have h1 : const a ≠ const b := fun h => hab (congrArg (fun k => k.toFun a) h)
  have h2 : const a ≠ poActId Y := fun h => hab (congrArg (fun k => k.toFun b) h)
  have h3 : const b ≠ poActId Y := fun h => hab (congrArg (fun k => k.toFun a) h).symm
  have h12 := hn _ _ h1; have h13 := hn _ _ h2; have h23 := hn _ _ h3
  have H : ∀ x y z : Bool, x = y ∨ x = z ∨ y = z := by decide
  rcases H ((inject (const a)).toFun true) ((inject (const b)).toFun true) ((inject (poActId Y)).toFun true) with h | h | h
  · exact h12 h
  · exact h13 h
  · exact h23 h

end OMA.P_mo_388691

open OMA.P_mo_388691

theorem OMA.solution : type_of% @OMA.S_mo_388691.main := by
  refine ⟨fun S m => ⟨cornerEquiv S _ m (idIso _)⟩, ?_, ?_, ?_⟩
  · intro S T h; obtain ⟨C⟩ := h; exact context S T C
  · refine ⟨natMon, natIdem, ?_, ?_, ⟨cornerEquiv natMon _ natIdem (idIso _)⟩⟩
    · intro h; have h' := congrArg (fun f : ℕ →o ℕ => f 1) h
      change 0 = 1 at h'; omega
    · refine ⟨⟨fun _ => 0, fun _ _ _ => le_rfl⟩, ⟨fun _ => 1, fun _ _ _ => le_rfl⟩, ?_, ?_⟩
      · intro n; exact Nat.zero_le _
      · intro h; have h' := congrArg (fun f : ℕ →o ℕ => f 0) h
        change 0 = 1 at h'; omega
  · exact ⟨boolMon, false, rfl, by change false ≠ true; decide, by change ∀ u v : Bool, ((u && false) && v) ≠ true; decide, notEquiv⟩
