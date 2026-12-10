import OMAStatements.S_mo_346011
import Mathlib.Tactic

open OMA.S_mo_346011

namespace OMA.P_mo_346011

def composeI {V W U : PersMod} {f g h k : ShiftMap}
    (I : Interleaving V W f g) (J : Interleaving W U h k) :
    Interleaving V U (h.comp f) (g.comp k) where
  toW := {
    app := fun t x => J.toW.app (f.toFun t) (I.toW.app t x)
    nat := by
      intro s t l x
      change (U.shift h).trans (f.mono l) (J.toW.app _ (I.toW.app _ x)) = _
      erw [J.toW.nat]
      change J.toW.app _ ((W.shift f).trans l (I.toW.app _ x)) = _
      erw [I.toW.nat] <;> rfl }
  toV := {
    app := fun t x => I.toV.app (k.toFun t) (J.toV.app t x)
    nat := by
      intro s t l x
      change (V.shift g).trans (k.mono l) (I.toV.app _ (J.toV.app _ x)) = _
      erw [I.toV.nat]
      change I.toV.app _ ((W.shift k).trans l (J.toV.app _ x)) = _
      erw [J.toV.nat] <;> rfl }
  left_tri := by
    intro t x
    change I.toV.app (k.toFun (h.toFun (f.toFun t)))
      (J.toV.app (h.toFun (f.toFun t)) (J.toW.app (f.toFun t) (I.toW.app t x))) = _
    erw [J.left_tri]
    erw [← I.toV.nat]
    change V.trans _ (I.toV.app (f.toFun t) (I.toW.app t x)) = _
    erw [I.left_tri, V.trans_comp] <;> rfl
  right_tri := by
    intro t x
    change J.toW.app (f.toFun (g.toFun (k.toFun t)))
      (I.toW.app (g.toFun (k.toFun t)) (I.toV.app (k.toFun t) (J.toV.app t x))) = _
    erw [I.right_tri]
    erw [← J.toW.nat]
    change U.trans _ (J.toW.app (k.toFun t) (J.toV.app t x)) = _
    erw [J.right_tri, U.trans_comp] <;> rfl

theorem colimLeft {V W : PersMod} {f g : ShiftMap} (I : Interleaving V W f g)
    (x : ColimInfty V) : colimMapOfShift I.toV (colimMapOfShift I.toW x) = x := by
  induction x using Quotient.inductionOn with
  | h p =>
    rcases p with ⟨t, x⟩
    change Quotient.mk (colimSetoid V) ⟨g.toFun (f.toFun t), I.toV.app _ (I.toW.app t x)⟩ =
      Quotient.mk (colimSetoid V) ⟨t, x⟩
    apply Quotient.sound
    refine ⟨g.toFun (f.toFun t), Nat.le_refl _, (g.comp f).ge_id t, ?_⟩
    change V.trans (Nat.le_refl _) (I.toV.app _ (I.toW.app t x)) = _
    erw [V.trans_id, I.left_tri] <;> rfl

def flipI {V W : PersMod} {f g : ShiftMap} (I : Interleaving V W f g) :
    Interleaving W V g f := ⟨I.toV, I.toW, I.right_tri, I.left_tri⟩

def subI (X : Type) (f g : X → Nat) (rho theta : ShiftMap)
    (hf : ∀ x, f x ≤ rho.toFun (g x)) (hg : ∀ x, g x ≤ theta.toFun (f x)) :
    Interleaving (sublevelPersMod X f) (sublevelPersMod X g) theta rho where
  toW := ⟨fun _ x => ⟨x.1, Nat.le_trans (hg x.1) (theta.mono x.2)⟩, fun _ _ => rfl⟩
  toV := ⟨fun _ x => ⟨x.1, Nat.le_trans (hf x.1) (rho.mono x.2)⟩, fun _ _ => rfl⟩
  left_tri := fun _ _ => rfl
  right_tri := fun _ _ => rfl

def vrHom {X Y : NatMetricSpace} (f : ShiftMap) (F : X.Carrier → Y.Carrier)
    (hf : ∀ x y, Y.dist (F x) (F y) ≤ f.toFun (X.dist x y)) :
    PersHom (vrPi0 X) ((vrPi0 Y).shift f) where
  app := fun t => Quotient.lift (fun x => Quotient.mk (vrSetoid Y (f.toFun t)) (F x))
    (fun x y h => by
      apply Quotient.sound
      change VRRel X t x y at h
      change VRRel Y (f.toFun t) (F x) (F y)
      induction h with
      | refl x => exact VRRel.refl _
      | step hd _ ih => exact VRRel.step (Nat.le_trans (hf _ _) (f.mono hd)) ih)
  nat := by
    intro s t h x
    induction x using Quotient.inductionOn with
    | h x => rfl

def coarseI {X Y : NatMetricSpace} {rho theta : ShiftMap} {c : Nat}
    (I : CoarseEquiv X Y rho theta c) :
    Interleaving (vrPi0 X) (vrPi0 Y) ((ShiftMap.add c).comp rho)
      ((ShiftMap.add c).comp theta) where
  toW := vrHom _ I.toY (fun x y => Nat.le_trans (I.ctrlY x y) (Nat.le_add_right _ _))
  toV := vrHom _ I.toX (fun x y => Nat.le_trans (I.ctrlX x y) (Nat.le_add_right _ _))
  left_tri := by
    intro t x
    induction x using Quotient.inductionOn with
    | h x =>
      apply Quotient.sound
      exact VRRel.step (Nat.le_trans (I.closeX x) (Nat.le_add_left _ _)) (VRRel.refl _)
  right_tri := by
    intro t x
    induction x using Quotient.inductionOn with
    | h x =>
      apply Quotient.sound
      exact VRRel.step (Nat.le_trans (I.closeY x) (Nat.le_add_left _ _)) (VRRel.refl _)

theorem affine_eq (A B c : Nat) (hA : 1 ≤ A) :
    (ShiftMap.add c).comp (ShiftMap.affine A B hA) = ShiftMap.affine A (B+c) hA := by
  unfold ShiftMap.comp ShiftMap.add ShiftMap.affine
  congr 1
  funext t
  exact Nat.add_assoc _ _ _

theorem quasiI {X Y : NatMetricSpace} {A B c : Nat} {hA : 1 ≤ A}
    (I : QuasiIsometry X Y A B c hA) :
    Nonempty (Interleaving (vrPi0 X) (vrPi0 Y) (ShiftMap.affine A (B+c) hA)
      (ShiftMap.affine A (B+c) hA)) := by
  have h := Nonempty.intro (coarseI I)
  erw [affine_eq] at h
  exact h

def two (n : Nat) : NatMetricSpace where
  Carrier := Bool
  dist := fun x y => if x = y then 0 else n
  dist_self := fun x => by simp
  dist_symm := fun x y => by cases x <;> cases y <;> simp
  dist_triangle := fun x y z => by cases x <;> cases y <;> cases z <;> simp

def twoQ (n : Nat) : QuasiIsometry (two n) (two (2*n)) 2 0 0 (by decide) where
  toY := id
  toX := id
  ctrlY := fun x y => by cases x <;> cases y <;> simp [two, ShiftMap.affine]
  ctrlX := fun x y => by
    cases x <;> cases y <;> simp [two, ShiftMap.affine] <;> omega
  closeX := fun x => Nat.le_of_eq ((two n).dist_self x)
  closeY := fun x => Nat.le_of_eq ((two (2*n)).dist_self x)

theorem twoRel_eq {n t : Nat} (h : t < n) {x y : Bool}
    (r : VRRel (two n) t x y) : x = y := by
  have aux : ∀ {a b : (two n).Carrier}, VRRel (two n) t a b → a = b := by
    intro a b r
    classical
    induction r with
    | refl x => rfl
    | @step a b c hd _ ih =>
      have hh : a = b := by
        by_contra hne
        simp only [two] at hd
        split at hd
        · contradiction
        · omega
      exact hh.trans ih
  exact aux r

theorem twoNo (d : Nat) :
    ¬ Nonempty (Interleaving (vrPi0 (two (2*d+1))) (vrPi0 (two (2*(2*d+1))))
      (ShiftMap.add d) (ShiftMap.add d)) := by
  classical
  rintro ⟨I⟩
  let n := 2*d+1
  let t := n
  let a : (vrPi0 (two (2*n))).obj t := Quotient.mk _ false
  let b : (vrPi0 (two (2*n))).obj t := Quotient.mk _ true
  have hcollapse (p q : (vrPi0 (two n)).obj (t+d)) : p = q := by
    induction p using Quotient.inductionOn with
    | h p =>
      induction q using Quotient.inductionOn with
      | h q =>
        apply Quotient.sound
        apply VRRel.step (y := q)
        · simp only [two]
          split <;> omega
        · exact VRRel.refl _
  have h := congrArg (I.toW.app (t+d)) (hcollapse (I.toV.app t a) (I.toV.app t b))
  change I.toW.app ((ShiftMap.add d).toFun t) (I.toV.app t a) =
    I.toW.app ((ShiftMap.add d).toFun t) (I.toV.app t b) at h
  erw [I.right_tri, I.right_tri] at h
  change Quotient.mk (vrSetoid (two (2*n)) (t+d+d)) false =
    Quotient.mk (vrSetoid (two (2*n)) (t+d+d)) true at h
  have r := Quotient.exact h
  have hne : t+d+d < 2*n := by dsimp [t,n]; omega
  have e := twoRel_eq hne r
  cases e

end OMA.P_mo_346011

open OMA.P_mo_346011

theorem OMA.solution : type_of% @OMA.S_mo_346011.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro V W U f g h k ⟨I⟩ ⟨J⟩
    exact ⟨composeI I J⟩
  · intro V W f g I
    exact ⟨colimLeft I, colimLeft (flipI I)⟩
  · intro X f g rho theta hf hg
    exact ⟨subI X f g rho theta hf hg⟩
  · rintro X Y rho theta c ⟨I⟩
    exact ⟨coarseI I⟩
  · rintro X Y A B c hA ⟨I⟩
    exact quasiI I
  · refine ⟨two, fun n => two (2*n), fun n => ⟨twoQ n⟩, fun n => quasiI (twoQ n), ?_⟩
    exact fun d => ⟨2*d+1, twoNo d⟩
  · refine ⟨constPersMod Bool, constPersMod Unit, ⟨false⟩, ⟨()⟩, ?_⟩
    rintro f g ⟨I⟩
    let F : Bool → Unit := I.toW.app 0
    let G : Unit → Bool := I.toV.app (f.toFun 0)
    have h : F false = F true := Subsingleton.elim _ _
    have e1 : G (F false) = false := I.left_tri 0 false
    have e2 : G (F true) = true := I.left_tri 0 true
    have he : false = true := e1.symm.trans ((congrArg G h).trans e2)
    cases he
