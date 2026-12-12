import OMAStatements.S_mo_479914
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_479914

namespace OMA.P479914

section Grp
variable {G : FinGroup}

theorem inv_mul_cancel_left' (a b : G.carrier) : G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

theorem mul_inv_cancel_left' (a b : G.carrier) : G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

theorem inv_eq_of_mul' {a c : G.carrier} (h : G.mul a c = G.one) : c = G.inv a := by
  have := inv_mul_cancel_left' a c
  rw [h, G.mul_one] at this
  exact this.symm

theorem inv_one' : G.inv G.one = G.one := (inv_eq_of_mul' (G.mul_one G.one)).symm

theorem inv_inv' (a : G.carrier) : G.inv (G.inv a) = a := (inv_eq_of_mul' (G.inv_mul a)).symm

theorem inv_mul_rev' (a b : G.carrier) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  refine (inv_eq_of_mul' ?_).symm
  rw [G.mul_assoc, mul_inv_cancel_left', G.mul_inv]

end Grp

theorem bact_congr {G : FinGroup} {H : Subgroup G} {T : Type} (B : SubgroupAction G H T)
    {h1 h2 : G.carrier} (e : h1 = h2) (p1 : H.mem h1) (p2 : H.mem h2) (t : T) :
    B.act h1 p1 t = B.act h2 p2 t := by
  subst e; rfl

theorem gmap_ext {G : FinGroup} {X Y : Type} {A : GAction G X} {B : GAction G Y}
    {φ ψ : GMap A B} (h : φ.toFun = ψ.toFun) : φ = ψ := by
  cases φ; cases ψ; cases h; rfl

theorem hmap_ext {G : FinGroup} {H : Subgroup G} {X Y : Type} {A : SubgroupAction G H X}
    {B : SubgroupAction G H Y} {φ ψ : HMap A B} (h : φ.toFun = ψ.toFun) : φ = ψ := by
  cases φ; cases ψ; cases h; rfl

/-- Coinduced action. -/
def coindAct (G : FinGroup) (H : Subgroup G) {T : Type} (B : SubgroupAction G H T) :
    GAction G (CoindH G H B) where
  act := fun g f => ⟨fun x => f.val (G.mul (G.inv g) x), fun x h hh => by
    show f.val (G.mul (G.inv g) (G.mul x h)) = B.act (G.inv h) _ (f.val (G.mul (G.inv g) x))
    rw [← G.mul_assoc]; exact f.property _ h hh⟩
  one_act := fun f => Subtype.ext (funext fun x => by
    show f.val (G.mul (G.inv G.one) x) = f.val x
    rw [inv_one', G.one_mul])
  mul_act := fun g1 g2 f => Subtype.ext (funext fun x => by
    show f.val (G.mul (G.inv (G.mul g1 g2)) x) = f.val (G.mul (G.inv g2) (G.mul (G.inv g1) x))
    rw [inv_mul_rev', G.mul_assoc])

/-- Left coset action. -/
def cosetAct (G : FinGroup) (H : Subgroup G) : GAction G (LeftCoset G H) where
  act := fun g => Quot.lift (fun x => mkCoset G H (G.mul g x)) (fun x1 x2 hx => by
    apply Quot.sound
    show H.mem (G.mul (G.inv (G.mul g x2)) (G.mul g x1))
    rw [inv_mul_rev', G.mul_assoc, inv_mul_cancel_left']
    exact hx)
  one_act := fun u => by
    induction u using Quot.ind with
    | mk x => show mkCoset G H (G.mul G.one x) = _; rw [G.one_mul]; rfl
  mul_act := fun g1 g2 u => by
    induction u using Quot.ind with
    | mk x => show mkCoset G H (G.mul (G.mul g1 g2) x) = mkCoset G H (G.mul g1 (G.mul g2 x))
              rw [G.mul_assoc]

/-- Exponential action. -/
def expAct (G : FinGroup) {Emb : Type} (A : GAction G Emb) (I : Type) : GAction G (Emb → I) where
  act := fun g f σ => f (A.act (G.inv g) σ)
  one_act := fun f => funext fun σ => by
    show f (A.act (G.inv G.one) σ) = f σ
    rw [inv_one', A.one_act]
  mul_act := fun g1 g2 f => funext fun σ => by
    show f (A.act (G.inv (G.mul g1 g2)) σ) = f (A.act (G.inv g2) (A.act (G.inv g1) σ))
    rw [inv_mul_rev', A.mul_act]

theorem part1a (G : FinGroup) (H : Subgroup G) (S T : Type)
       (A : GAction G S) (B : SubgroupAction G H T) :
       ∃ (C : GAction G (CoindH G H B))
         (toH : GMap A C → HMap (resHAction G H A) B)
         (ofH : HMap (resHAction G H A) B → GMap A C),
         IsCoindHAction G H B C ∧
         (∀ φ, ofH (toH φ) = φ) ∧
         (∀ ψ, toH (ofH ψ) = ψ) := by
  refine ⟨coindAct G H B,
    fun φ => ⟨fun s => (φ.toFun s).val G.one, fun {h} hh s => ?_⟩,
    fun ψ => ⟨fun s => ⟨fun g => ψ.toFun (A.act (G.inv g) s), fun g h hh => ?_⟩, fun g s => ?_⟩,
    fun g f x => rfl, fun φ => ?_, fun ψ => ?_⟩
  · show (φ.toFun (A.act h s)).val G.one = B.act h hh ((φ.toFun s).val G.one)
    rw [φ.map_act]
    show (φ.toFun s).val (G.mul (G.inv h) G.one) = _
    have := (φ.toFun s).property G.one (G.inv h) (H.inv_mem hh)
    rw [G.one_mul] at this
    rw [G.mul_one, this]
    exact bact_congr B (inv_inv' h) _ _ _
  · show ψ.toFun (A.act (G.inv (G.mul g h)) s) = B.act (G.inv h) _ (ψ.toFun (A.act (G.inv g) s))
    rw [inv_mul_rev', A.mul_act]
    exact ψ.map_act (H.inv_mem hh) _
  · apply Subtype.ext; funext x
    show ψ.toFun (A.act (G.inv x) (A.act g s)) = ψ.toFun (A.act (G.inv (G.mul (G.inv g) x)) s)
    rw [inv_mul_rev', inv_inv', A.mul_act]
  · apply gmap_ext; funext s; apply Subtype.ext; funext g
    show (φ.toFun (A.act (G.inv g) s)).val G.one = (φ.toFun s).val g
    rw [φ.map_act]
    show (φ.toFun s).val (G.mul (G.inv (G.inv g)) G.one) = _
    rw [inv_inv', G.mul_one]
  · apply hmap_ext; funext s
    show ψ.toFun (A.act (G.inv G.one) s) = ψ.toFun s
    rw [inv_one', A.one_act]

theorem part1b (G : FinGroup) (H : Subgroup G) (I : Type) :
       ∃ (C : GAction G (CoindH G H (trivHAction G H I)))
         (L : GAction G (LeftCoset G H))
         (E : GAction G (LeftCoset G H → I))
         (e : GEquiv C E),
         IsCoindHAction G H (trivHAction G H I) C ∧
         IsLeftCosetAction G H L ∧
         IsExpAction G L I E ∧
         ∀ f g, e.toMap.toFun f (mkCoset G H g) = f.val g := by
  let C := coindAct G H (trivHAction G H I)
  let L := cosetAct G H
  let E := expAct G L I
  have wd : ∀ (f : CoindH G H (trivHAction G H I)) (x1 x2 : G.carrier),
      LeftCosetRel G H x1 x2 → f.val x1 = f.val x2 := by
    intro f x1 x2 hx
    have := f.property x2 (G.mul (G.inv x2) x1) hx
    rw [mul_inv_cancel_left'] at this
    exact this
  let e : GEquiv C E :=
    { toMap := ⟨fun f => Quot.lift f.val (wd f), fun g f => by
        funext σ
        induction σ using Quot.ind with
        | mk x => rfl⟩
      invMap := ⟨fun u => ⟨fun g => u (mkCoset G H g), fun g h hh => by
        show u (mkCoset G H (G.mul g h)) = u (mkCoset G H g)
        congr 1
        apply Quot.sound
        show H.mem (G.mul (G.inv g) (G.mul g h))
        rw [inv_mul_cancel_left']; exact hh⟩, fun g u => rfl⟩
      left_inv := fun f => rfl
      right_inv := fun u => by
        funext σ
        induction σ using Quot.ind with
        | mk x => rfl }
  exact ⟨C, L, E, e, fun g f x => rfl, fun g1 g2 => rfl, fun g f σ => rfl, fun f g => rfl⟩

theorem part1c (G : FinGroup) (X : Type) (A : GAction G X) (x : X) :
       ∃ (Stab : Subgroup G)
         (L : GAction G (LeftCoset G Stab))
         (O : GAction G (OrbitSub A x))
         (φ : GMap L O),
         (∀ g, Stab.mem g ↔ A.act g x = x) ∧
         IsLeftCosetAction G Stab L ∧
         IsOrbitAction A x O ∧
         (∀ u v, φ.toFun u = φ.toFun v → u = v) ∧
         (∀ y, ∃ u, φ.toFun u = y) ∧
         ∀ g, (φ.toFun (mkCoset G Stab g)).val = A.act g x := by
  let Stab : Subgroup G :=
    { mem := fun g => A.act g x = x
      one_mem := A.one_act x
      mul_mem := fun {a b} ha hb => by
        show A.act (G.mul a b) x = x
        rw [A.mul_act, hb, ha]
      inv_mem := fun {a} ha => by
        show A.act (G.inv a) x = x
        conv_lhs => rw [← ha]
        rw [← A.mul_act, G.inv_mul, A.one_act] }
  let O : GAction G (OrbitSub A x) :=
    { act := fun g y => ⟨A.act g y.val, by
        obtain ⟨g', hg'⟩ := y.property
        exact ⟨G.mul g g', by rw [A.mul_act, hg']⟩⟩
      one_act := fun y => Subtype.ext (A.one_act y.val)
      mul_act := fun g1 g2 y => Subtype.ext (A.mul_act g1 g2 y.val) }
  let L := cosetAct G Stab
  have wd : ∀ g1 g2 : G.carrier, LeftCosetRel G Stab g1 g2 →
      (⟨A.act g1 x, ⟨g1, rfl⟩⟩ : OrbitSub A x) = ⟨A.act g2 x, ⟨g2, rfl⟩⟩ := by
    intro g1 g2 h
    apply Subtype.ext
    show A.act g1 x = A.act g2 x
    have h' : A.act (G.mul (G.inv g2) g1) x = x := h
    calc A.act g1 x = A.act (G.mul g2 (G.mul (G.inv g2) g1)) x := by rw [mul_inv_cancel_left']
      _ = A.act g2 x := by rw [A.mul_act, h']
  let φ : GMap L O :=
    { toFun := Quot.lift (fun g => (⟨A.act g x, ⟨g, rfl⟩⟩ : OrbitSub A x)) wd
      map_act := fun g u => by
        induction u using Quot.ind with
        | mk g2 => exact Subtype.ext (A.mul_act g g2 x) }
  refine ⟨Stab, L, O, φ, fun g => Iff.rfl, fun g1 g2 => rfl, fun g y => rfl, ?_, ?_, fun g => rfl⟩
  · intro u v huv
    induction u using Quot.ind with
    | mk g1 =>
    induction v using Quot.ind with
    | mk g2 =>
      have h : A.act g1 x = A.act g2 x := congrArg Subtype.val huv
      apply Quot.sound
      show A.act (G.mul (G.inv g2) g1) x = x
      rw [A.mul_act, h, ← A.mul_act, G.inv_mul, A.one_act]
  · rintro ⟨y, g, rfl⟩
    exact ⟨mkCoset G Stab g, rfl⟩

end OMA.P479914

namespace OMA.P479914

def c2E : GAction c2Group (Bool → Fin 2) := expAct c2Group c2RegAction (Fin 2)

theorem part2a : ∃ E : GAction c2Group (Bool → Fin 2),
       IsExpAction c2Group c2RegAction (Fin 2) E ∧
       (∀ f : Bool → Fin 2, ∃ k : Fin 3, InSameOrbit E (c2OrbitRep k) f) ∧
       (∀ k1 k2 : Fin 3, InSameOrbit E (c2OrbitRep k1) (c2OrbitRep k2) → k1 = k2) ∧
       (∀ g : Bool, E.act g (c2OrbitRep ⟨0, by decide⟩) = c2OrbitRep ⟨0, by decide⟩) ∧
       (∀ g : Bool, E.act g (c2OrbitRep ⟨1, by decide⟩) = c2OrbitRep ⟨1, by decide⟩) ∧
       (∀ g : Bool, E.act g (c2OrbitRep ⟨2, by decide⟩) = c2OrbitRep ⟨2, by decide⟩ ↔ g = false) := by
  refine ⟨c2E, fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show ∀ f : Bool → Fin 2, ∃ k : Fin 3, ∃ g : Bool, c2E.act g (c2OrbitRep k) = f
    decide
  · show ∀ k1 k2 : Fin 3, (∃ g : Bool, c2E.act g (c2OrbitRep k1) = c2OrbitRep k2) → k1 = k2
    decide
  · decide
  · decide
  · decide

def s3G : FinGroup where
  carrier := Fin 6
  one := ⟨0, by decide⟩
  mul := s3Mul
  inv := s3Inv
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

def act3 : GAction s3G (Fin 3) where
  act := s3Apply
  one_act := by decide
  mul_act := by
    show ∀ (g1 g2 : Fin 6) (x : Fin 3), s3Apply (s3Mul g1 g2) x = s3Apply g1 (s3Apply g2 x)
    decide

def s3E : GAction s3G (Fin 3 → Fin 3) := expAct s3G act3 (Fin 3)

theorem s3_cover : ∀ f : Fin 3 → Fin 3, ∃ k : Fin 10, ∃ g : Fin 6, s3E.act g (s3OrbitRep k) = f := by
  decide

theorem s3_distinct : ∀ k1 k2 : Fin 10,
    (∃ g : Fin 6, s3E.act g (s3OrbitRep k1) = s3OrbitRep k2) → k1 = k2 := by
  decide

theorem part2b : ∃ (G : FinGroup) (act3 : GAction G (Fin 3)) (E : GAction G (Fin 3 → Fin 3))
       (eG : G.carrier = Fin 6),
       IsS3Group G ∧
       (∀ g i, act3.act (eG.symm ▸ g) i = s3Apply g i) ∧
       IsExpAction G act3 (Fin 3) E ∧
       (∀ f : Fin 3 → Fin 3, ∃ k : Fin 10, InSameOrbit E (s3OrbitRep k) f) ∧
       (∀ k1 k2 : Fin 10, InSameOrbit E (s3OrbitRep k1) (s3OrbitRep k2) → k1 = k2) ∧
       (∀ k : Fin 10,
         countFin 6 (fun g =>
           decide (∀ i : Fin 3, E.act (eG.symm ▸ g) (s3OrbitRep k) i = s3OrbitRep k i)) =
           s3ExpectedStabOrder k ∧
         s3ExpectedStabOrder k * s3ExpectedOrbitSize k = 6) ∧
       sumFin 10 s3ExpectedOrbitSize = 27 := by
  refine ⟨s3G, act3, s3E, rfl, ⟨rfl, rfl, fun a b => rfl, fun a => rfl⟩, fun g i => rfl,
    fun _ _ _ => rfl, s3_cover, s3_distinct, ?_, ?_⟩
  · decide
  · decide

theorem sumFin_eq (n : Nat) (f : Fin n → Nat) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl

theorem part3a (n d : Nat) :
       ∃ (toFlat : ∀ (B : Type), (Fin d → Fin n → B) → (Fin (n * d) → B))
         (ofFlat : ∀ (B : Type), (Fin (n * d) → B) → (Fin d → Fin n → B)),
         (∀ B v, ofFlat B (toFlat B v) = v) ∧
         (∀ B w, toFlat B (ofFlat B w) = w) ∧
         (∀ (B B' : Type) (φ : B → B') (v : Fin d → Fin n → B),
           toFlat B' (fun j i => φ (v j i)) = fun idx => φ (toFlat B v idx)) := by
  refine ⟨fun B v idx => v (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1,
    fun B w j i => w (finProdFinEquiv (i, j)), ?_, ?_, fun _ _ _ _ => rfl⟩
  · intro B v; funext j i; simp
  · intro B w; funext idx
    show w (finProdFinEquiv ((finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2)) = w idx
    rw [Prod.mk.eta, Equiv.apply_symm_apply]

theorem part3b (G : FinGroup) (n r : Nat) (actE : GAction G (Fin n)) (d : Fin r → Nat)
       (f : Fin n → Fin r) (g : G.carrier) :
       fiberDim n r d (fun i => f (actE.act (G.inv g) i)) = fiberDim n r d f := by
  unfold fiberDim
  rw [sumFin_eq, sumFin_eq]
  let e : Fin n ≃ Fin n :=
    { toFun := actE.act (G.inv g)
      invFun := actE.act g
      left_inv := fun i => by
        show actE.act g (actE.act (G.inv g) i) = i
        rw [← actE.mul_act, G.mul_inv, actE.one_act]
      right_inv := fun i => by
        show actE.act (G.inv g) (actE.act g i) = i
        rw [← actE.mul_act, G.inv_mul, actE.one_act] }
  exact Equiv.sum_comp e (fun i => d (f i))

theorem part3c (d : Fin 3 → Nat) :
       fiberDim 3 3 d (s3OrbitRep ⟨0, by decide⟩) = 3 * d ⟨0, by decide⟩ ∧
       fiberDim 3 3 d (s3OrbitRep ⟨3, by decide⟩) = 2 * d ⟨0, by decide⟩ + d ⟨1, by decide⟩ ∧
       fiberDim 3 3 d (s3OrbitRep ⟨9, by decide⟩) =
         d ⟨0, by decide⟩ + d ⟨1, by decide⟩ + d ⟨2, by decide⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · show 0 + _ + _ + _ = _
    simp only [s3OrbitRep]
    omega

end OMA.P479914

theorem OMA.solution : type_of% @OMA.S_mo_479914.main :=
  ⟨OMA.P479914.part1a, OMA.P479914.part1b, OMA.P479914.part1c, OMA.P479914.part2a,
    OMA.P479914.part2b, OMA.P479914.part3a, OMA.P479914.part3b, OMA.P479914.part3c⟩
