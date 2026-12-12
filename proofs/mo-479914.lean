import OMAStatements.S_mo_479914
import Mathlib

open OMA.S_mo_479914

namespace OMA.P_mo_479914

variable (G : FinGroup)

lemma cancel (a b : G.carrier) : G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

lemma cancel' (a b : G.carrier) : G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

lemma inverse (a b : G.carrier) (h : G.mul a b = G.one) : G.inv a = b := by
  have e := cancel G a b
  rwa [h, G.mul_one] at e

lemma invOne : G.inv G.one = G.one := inverse G _ _ (G.one_mul _)

lemma invInv (a : G.carrier) : G.inv (G.inv a) = a := inverse G _ _ (G.inv_mul a)

lemma invProd (a b : G.carrier) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply inverse
  rw [G.mul_assoc, cancel', G.mul_inv]

def coind (H : Subgroup G) {T : Type} (B : SubgroupAction G H T) :
    GAction G (CoindH G H B) where
  act g f := ⟨fun x => f.val (G.mul (G.inv g) x), fun x h hh => by
    change f.val (G.mul (G.inv g) (G.mul x h)) = B.act (G.inv h) (H.inv_mem hh) _
    rw [← G.mul_assoc]
    exact f.property _ _ hh⟩
  one_act f := Subtype.ext (funext fun x => by simp [invOne, G.one_mul])
  mul_act a b f := Subtype.ext (funext fun x => by
    change f.val (G.mul (G.inv (G.mul a b)) x) =
      f.val (G.mul (G.inv b) (G.mul (G.inv a) x))
    rw [invProd, G.mul_assoc])

lemma subgroupActCongr {H : Subgroup G} {T : Type} (B : SubgroupAction G H T)
    {a b : G.carrier} (e : a = b) (ha : H.mem a) (hb : H.mem b) (t : T) :
    B.act a ha t = B.act b hb t := by
  subst b
  rfl

def restrictMap (H : Subgroup G) {S T : Type} (A : GAction G S)
    (B : SubgroupAction G H T) (φ : GMap A (coind G H B)) :
    HMap (resHAction G H A) B where
  toFun s := (φ.toFun s).val G.one
  map_act {h} hh s := by
    change (φ.toFun (A.act h s)).val G.one = _
    rw [φ.map_act]
    change (φ.toFun s).val (G.mul (G.inv h) G.one) = _
    rw [G.mul_one]
    have e := (φ.toFun s).property G.one (G.inv h) (H.inv_mem hh)
    simp only [G.one_mul] at e
    exact e.trans (subgroupActCongr G B (invInv G h) _ hh _)

def extendMap (H : Subgroup G) {S T : Type} (A : GAction G S)
    (B : SubgroupAction G H T) (ψ : HMap (resHAction G H A) B) :
    GMap A (coind G H B) where
  toFun s := ⟨fun g => ψ.toFun (A.act (G.inv g) s), fun g h hh => by
    change ψ.toFun (A.act (G.inv (G.mul g h)) s) = B.act (G.inv h) (H.inv_mem hh) _
    rw [invProd, A.mul_act]
    exact ψ.map_act (H.inv_mem hh) _⟩
  map_act g s := Subtype.ext (funext fun x => by
    change ψ.toFun (A.act (G.inv x) (A.act g s)) =
      ψ.toFun (A.act (G.inv (G.mul (G.inv g) x)) s)
    rw [invProd, invInv, A.mul_act])

lemma translateRel (H : Subgroup G) (g a b : G.carrier) :
    LeftCosetRel G H a b → LeftCosetRel G H (G.mul g a) (G.mul g b) := by
  intro h
  unfold LeftCosetRel
  rwa [invProd, G.mul_assoc, cancel]

def coset (H : Subgroup G) : GAction G (LeftCoset G H) where
  act g := Quot.map (G.mul g) (fun {_ _} h => translateRel G H g _ _ h)
  one_act := by rintro ⟨x⟩; exact congrArg (mkCoset G H) (G.one_mul x)
  mul_act g h := by rintro ⟨x⟩; exact congrArg (mkCoset G H) (G.mul_assoc g h x)

def exponential {X I : Type} (A : GAction G X) : GAction G (X → I) where
  act g f x := f (A.act (G.inv g) x)
  one_act f := funext fun x => by rw [invOne, A.one_act]
  mul_act g h f := funext fun x => by rw [invProd, A.mul_act]

def descend (H : Subgroup G) {I : Type} :
    GEquiv (coind G H (trivHAction G H I)) (exponential G (I := I) (coset G H)) where
  toMap :=
    { toFun := fun f => Quot.lift f.val (fun a b h => by
        have e := f.property b (G.mul (G.inv b) a) h
        rwa [cancel'] at e)
      map_act := fun g f => by funext q; rcases q with ⟨q⟩; rfl }
  invMap :=
    { toFun := fun f => ⟨fun g => f (mkCoset G H g), fun g h hh => by
        apply congrArg f
        apply Quot.sound
        unfold LeftCosetRel
        rwa [cancel]⟩
      map_act := fun _ _ => rfl }
  left_inv := fun _ => rfl
  right_inv := fun f => by funext q; rcases q with ⟨q⟩; rfl

def stabilizer {X : Type} (A : GAction G X) (x : X) : Subgroup G where
  mem g := A.act g x = x
  one_mem := A.one_act x
  mul_mem ha hb := by simp only [A.mul_act, hb, ha]
  inv_mem {a} ha := by
    have e := A.mul_act (G.inv a) a x
    rwa [G.inv_mul, A.one_act, ha, eq_comm] at e

def orbit {X : Type} (A : GAction G X) (x : X) : GAction G (OrbitSub A x) where
  act g y := ⟨A.act g y.val, by
    obtain ⟨h, e⟩ := y.property
    exact ⟨G.mul g h, by rw [A.mul_act, e]⟩⟩
  one_act y := Subtype.ext (A.one_act y.val)
  mul_act g h y := Subtype.ext (A.mul_act g h y.val)

lemma orbitRel {X : Type} (A : GAction G X) (x : X) (a b : G.carrier) :
    LeftCosetRel G (stabilizer G A x) a b ↔ A.act a x = A.act b x := by
  change A.act (G.mul (G.inv b) a) x = x ↔ _
  rw [A.mul_act]
  constructor
  · intro h
    have e := congrArg (A.act b) h
    simpa only [← A.mul_act, cancel'] using e
  · intro h
    rw [h, ← A.mul_act, G.inv_mul, A.one_act]

def orbitMap {X : Type} (A : GAction G X) (x : X) :
    GMap (coset G (stabilizer G A x)) (orbit G A x) where
  toFun := Quot.lift (fun g => ⟨A.act g x, ⟨g, rfl⟩⟩)
    (fun a b h => Subtype.ext ((orbitRel G A x a b).mp h))
  map_act g := by rintro ⟨q⟩; exact Subtype.ext (A.mul_act g _ x)

def cubic : FinGroup where
  carrier := Fin 6
  one := 0
  mul := s3Mul
  inv := s3Inv
  mul_assoc := by decide +kernel
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  inv_mul := by decide +kernel
  mul_inv := by decide +kernel

def cubicAction : GAction cubic (Fin 3) where
  act := s3Apply
  one_act := by decide +kernel
  mul_act := by
    change ∀ (a b : Fin 6) (x : Fin 3), s3Apply (s3Mul a b) x = s3Apply a (s3Apply b x)
    decide +kernel

lemma gmapExt {G : FinGroup} {X Y : Type} {A : GAction G X} {B : GAction G Y}
    (f g : GMap A B) (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

lemma hmapExt {G : FinGroup} {H : Subgroup G} {X Y : Type}
    {A : SubgroupAction G H X} {B : SubgroupAction G H Y}
    (f g : HMap A B) (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

lemma sumEq (n : Nat) (f : Fin n → Nat) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, Fin.sum_univ_castSucc, ih]; rfl

end OMA.P_mo_479914

open OMA.P_mo_479914

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_479914.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G H S T A B
    refine ⟨coind G H B, restrictMap G H A B, extendMap G H A B, ?_, ?_, ?_⟩
    · exact fun _ _ _ => rfl
    · intro φ
      have h : (extendMap G H A B (restrictMap G H A B φ)).toFun = φ.toFun := by
        funext s
        apply Subtype.ext
        funext g
        change (φ.toFun (A.act (G.inv g) s)).val G.one = (φ.toFun s).val g
        rw [φ.map_act]
        change (φ.toFun s).val (G.mul (G.inv (G.inv g)) G.one) = _
        rw [invInv, G.mul_one]
      exact gmapExt _ _ h
    · intro ψ
      have h : (restrictMap G H A B (extendMap G H A B ψ)).toFun = ψ.toFun := by
        funext s
        change ψ.toFun (A.act (G.inv G.one) s) = _
        rw [invOne, A.one_act]
      exact hmapExt _ _ h
  · intro G H I
    exact ⟨coind G H _, coset G H, exponential G _, descend G H,
      fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  · intro G X A x
    refine ⟨stabilizer G A x, coset G _, orbit G A x, orbitMap G A x,
      fun _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, fun _ => rfl⟩
    · rintro ⟨a⟩ ⟨b⟩ h
      exact Quot.sound ((orbitRel G A x a b).mpr (congrArg Subtype.val h))
    · rintro ⟨y, g, rfl⟩
      exact ⟨mkCoset G _ g, rfl⟩
  · let E : GAction c2Group (Bool → Fin 2) := exponential c2Group c2RegAction
    refine ⟨E, fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · have h : ∀ f : Bool → Fin 2, ∃ k : Fin 3, ∃ g : Bool,
          E.act g (c2OrbitRep k) = f := by decide +kernel
      exact h
    · have h : ∀ (a b : Fin 3) (g : Bool),
          E.act g (c2OrbitRep a) = c2OrbitRep b → a = b := by decide +kernel
      rintro a b ⟨g, hg⟩
      exact h a b g hg
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · let E : GAction cubic (Fin 3 → Fin 3) := exponential cubic cubicAction
    refine ⟨cubic, cubicAction, E, rfl, ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩,
      fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · have h : ∀ f : Fin 3 → Fin 3, ∃ k : Fin 10, ∃ g : Fin 6,
          E.act g (s3OrbitRep k) = f := by decide +kernel
      exact h
    · have h : ∀ (a b : Fin 10) (g : Fin 6),
          E.act g (s3OrbitRep a) = s3OrbitRep b → a = b := by decide +kernel
      rintro a b ⟨g, hg⟩
      exact h a b g hg
    · decide +kernel
    · decide +kernel
  · intro n d
    let e : Fin n × Fin d ≃ Fin (n * d) := finProdFinEquiv
    refine ⟨fun _ v k => v (e.symm k).2 (e.symm k).1, fun _ w j i => w (e (i, j)),
      ?_, ?_, fun _ _ _ _ => rfl⟩
    · intro B v
      funext j i
      change v (e.symm (e (i, j))).2 (e.symm (e (i, j))).1 = v j i
      rw [e.symm_apply_apply]
    · intro B w
      funext k
      exact congrArg w (e.apply_symm_apply k)
  · intro G n r A d f g
    let e : Fin n ≃ Fin n :=
      ⟨A.act (G.inv g), A.act g,
        fun i => by rw [← A.mul_act, G.mul_inv, A.one_act],
        fun i => by rw [← A.mul_act, G.inv_mul, A.one_act]⟩
    unfold fiberDim
    rw [sumEq, sumEq]
    exact Equiv.sum_comp e (fun i => d (f i))
  · intro d
    constructor
    · change 0 + d 0 + d 0 + d 0 = 3 * d 0
      omega
    · constructor
      · change 0 + d 0 + d 0 + d 1 = 2 * d 0 + d 1
        omega
      · change 0 + d 0 + d 1 + d 2 = d 0 + d 1 + d 2
        omega
