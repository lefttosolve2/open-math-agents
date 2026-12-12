import OMAStatements.S_mo_239240
import Mathlib
-- Credit: @pankajarm

namespace OMA.X186w7B

open OMA.S_mo_239240

universe u

instance instAddX (A : CochainComplex.{u}) (n : Nat) : Add (A.X n) := ⟨A.add n⟩
instance instNegX (A : CochainComplex.{u}) (n : Nat) : Neg (A.X n) := ⟨A.neg n⟩
instance instZeroX (A : CochainComplex.{u}) (n : Nat) : Zero (A.X n) := ⟨A.zero n⟩

instance instGrpX (A : CochainComplex.{u}) (n : Nat) : AddCommGroup (A.X n) :=
  { AddGroup.ofLeftAxioms (A.add_assoc n) (A.zero_add n) (A.neg_add_cancel n) with
    add_comm := A.add_comm n }

@[simp] theorem addE (A : CochainComplex.{u}) (n : Nat) (x y : A.X n) : A.add n x y = x + y := rfl
@[simp] theorem negE (A : CochainComplex.{u}) (n : Nat) (x : A.X n) : A.neg n x = -x := rfl
@[simp] theorem zeroE (A : CochainComplex.{u}) (n : Nat) : A.zero n = 0 := rfl

def dHom (A : CochainComplex.{u}) (n : Nat) : A.X n →+ A.X (n + 1) :=
  AddMonoidHom.mk' (A.d n) (A.d_add n)

@[simp] theorem d_zero (A : CochainComplex.{u}) (n : Nat) : A.d n 0 = 0 := (dHom A n).map_zero
@[simp] theorem d_neg (A : CochainComplex.{u}) (n : Nat) (x : A.X n) : A.d n (-x) = -A.d n x :=
  (dHom A n).map_neg x
@[simp] theorem d_sub (A : CochainComplex.{u}) (n : Nat) (x y : A.X n) :
    A.d n (x - y) = A.d n x - A.d n y := (dHom A n).map_sub x y
@[simp] theorem d_add' (A : CochainComplex.{u}) (n : Nat) (x y : A.X n) :
    A.d n (x + y) = A.d n x + A.d n y := A.d_add n x y
@[simp] theorem d_sq' (A : CochainComplex.{u}) (n : Nat) (x : A.X n) :
    A.d (n + 1) (A.d n x) = 0 := A.d_sq n x

def mHom {A B : CochainComplex.{u}} (f : CochainMap A B) (n : Nat) : A.X n →+ B.X n :=
  AddMonoidHom.mk' (f.toFun n) (f.map_add n)

@[simp] theorem m_zero {A B : CochainComplex.{u}} (f : CochainMap A B) (n : Nat) :
    f.toFun n 0 = 0 := (mHom f n).map_zero
@[simp] theorem m_neg {A B : CochainComplex.{u}} (f : CochainMap A B) (n : Nat) (x : A.X n) :
    f.toFun n (-x) = -f.toFun n x := (mHom f n).map_neg x
@[simp] theorem m_sub {A B : CochainComplex.{u}} (f : CochainMap A B) (n : Nat) (x y : A.X n) :
    f.toFun n (x - y) = f.toFun n x - f.toFun n y := (mHom f n).map_sub x y
@[simp] theorem m_add {A B : CochainComplex.{u}} (f : CochainMap A B) (n : Nat) (x y : A.X n) :
    f.toFun n (x + y) = f.toFun n x + f.toFun n y := f.map_add n x y

theorem quasiOfHeq {A B : CochainComplex.{u}} (f : CochainMap A B)
    (h : IsChainHomotopyEquiv f) : IsQuasiIso f := by
  obtain ⟨g, ⟨H1, h10, h1s⟩, ⟨H2, h20, h2s⟩⟩ := h
  simp only [CochainMap.comp, CochainMap.id, addE, negE] at h10 h1s h20 h2s
  intro n
  refine ⟨?_, ?_⟩
  · intro x hx hfx
    unfold IsCocycle at hx
    simp only [zeroE] at hx
    cases n with
    | zero =>
      simp only [IsCoboundary, zeroE] at hfx ⊢
      have e0 := h10 0
      have e1 := h10 x
      simp only [d_zero, m_zero, neg_zero, add_zero] at e0
      rw [hx, e0, hfx, m_zero, zero_add] at e1
      exact neg_eq_zero.mp e1.symm
    | succ n =>
      obtain ⟨y0, hy0⟩ := hfx
      have e0 := h1s n 0
      have e1 := h1s n x
      simp only [d_zero, m_zero, neg_zero, add_zero] at e0
      rw [hx] at e1
      refine ⟨g.toFun n y0 - H1 n x + H1 n 0, ?_⟩
      have e2 : A.d n (H1 n x) = g.toFun (n + 1) (f.toFun (n + 1) x) + -x - H1 (n + 1) 0 :=
        eq_sub_of_add_eq e1
      have e3 : A.d n (H1 n 0) = -H1 (n + 1) 0 := eq_neg_of_add_eq_zero_left e0
      rw [d_add', d_sub, e2, e3, g.comm_d, hy0]
      abel
  · intro y hy
    unfold IsCocycle at hy
    simp only [zeroE] at hy
    refine ⟨g.toFun n y, ?_, ?_⟩
    · unfold IsCocycle
      rw [g.comm_d, hy]
      simp
    · cases n with
      | zero =>
        simp only [IsCoboundary, zeroE, addE, negE]
        have e0 := h20 0
        have e1 := h20 y
        simp only [d_zero, m_zero, neg_zero, add_zero] at e0
        rw [hy, e0] at e1
        exact e1.symm
      | succ n =>
        simp only [IsCoboundary, addE, negE]
        have e0 := h2s n 0
        have e1 := h2s n y
        simp only [d_zero, m_zero, neg_zero, add_zero] at e0
        rw [hy] at e1
        refine ⟨H2 n y - H2 n 0, ?_⟩
        have e2 : B.d n (H2 n y) = f.toFun (n + 1) (g.toFun (n + 1) y) + -y - H2 (n + 1) 0 :=
          eq_sub_of_add_eq e1
        have e3 : B.d n (H2 n 0) = -H2 (n + 1) 0 := eq_neg_of_add_eq_zero_left e0
        rw [d_sub, e2, e3]
        abel


def EX (C : CochainComplex.{u}) : Nat → Type u
  | 0 => PUnit
  | n + 1 => C.X n

instance exGrp (C : CochainComplex.{u}) : (n : Nat) → AddCommGroup (EX C n)
  | 0 => show AddCommGroup PUnit from inferInstance
  | n + 1 => instGrpX C n

def delta (C : CochainComplex.{u}) : (n : Nat) → EX C n → C.X n
  | 0, _ => 0
  | n + 1, y => C.d n y

theorem delta_add (C : CochainComplex.{u}) : ∀ (n : Nat) (x y : EX C n),
    delta C n (x + y) = delta C n x + delta C n y
  | 0, _, _ => (add_zero 0).symm
  | n + 1, x, y => C.d_add n x y

theorem delta_zero (C : CochainComplex.{u}) : ∀ (n : Nat), delta C n 0 = 0
  | 0 => rfl
  | n + 1 => d_zero C n

theorem d_delta (C : CochainComplex.{u}) : ∀ (n : Nat) (y : EX C n), C.d n (delta C n y) = 0
  | 0, _ => d_zero C 0
  | n + 1, y => C.d_sq n y

def pathC (A C : CochainComplex.{u}) : CochainComplex.{u} where
  X n := A.X n × C.X n × EX C n
  zero _ := 0
  add _ p q := p + q
  neg _ p := -p
  add_assoc _ := add_assoc
  zero_add _ := zero_add
  add_comm _ := add_comm
  neg_add_cancel _ := neg_add_cancel
  d n p := (A.d n p.1, 0, (p.2.1 : EX C (n + 1)))
  d_add n p q := by
    refine Prod.ext (A.d_add n _ _) (Prod.ext (add_zero 0).symm rfl)
  d_sq n p := Prod.ext (A.d_sq n _) rfl

def iotaM (A C : CochainComplex.{u}) : CochainMap A (pathC A C) where
  toFun _ a := (a, 0, 0)
  map_add n x y := Prod.ext rfl (Prod.ext (add_zero 0).symm (add_zero 0).symm)
  comm_d _ _ := rfl

def retM (A C : CochainComplex.{u}) : CochainMap (pathC A C) A where
  toFun _ p := p.1
  map_add _ _ _ := rfl
  comm_d _ _ := rfl

def piM {A C : CochainComplex.{u}} (f : CochainMap A C) : CochainMap (pathC A C) C where
  toFun n p := f.toFun n p.1 + p.2.1 + delta C n p.2.2
  map_add n x y := by
    show f.toFun n (x.1 + y.1) + (x.2.1 + y.2.1) + delta C n (x.2.2 + y.2.2) = _
    rw [m_add, delta_add, addE]
    abel
  comm_d n p := by
    show C.d n (f.toFun n p.1 + p.2.1 + delta C n p.2.2) =
      f.toFun (n + 1) (A.d n p.1) + 0 + C.d n p.2.1
    rw [d_add', d_add', d_delta, f.comm_d]
    abel

theorem pathOne (A C : CochainComplex.{u}) (f : CochainMap A C) :
    ∃ (P : CochainComplex.{u}) (ι : CochainMap A P) (π : CochainMap P C),
      MapEq (CochainMap.comp π ι) f ∧ IsChainHomotopyEquiv ι ∧ IsQuasiIso ι ∧
        IsDegreewiseSurj π := by
  have heq : IsChainHomotopyEquiv (iotaM A C) := by
    refine ⟨retM A C, ⟨fun _ _ => 0, ?_, ?_⟩, ⟨fun n p => (0, -(p.2.2 : C.X n), 0), ?_, ?_⟩⟩
    · intro x
      show (0 : A.X 0) = x + -x
      simp
    · intro n x
      show A.d n 0 + 0 = x + -x
      simp
    · intro x
      show ((0 : A.X 0), -x.2.1, (0 : EX C 0)) = ((x.1, 0, 0) : A.X 0 × C.X 0 × EX C 0) + -(show A.X 0 × C.X 0 × EX C 0 from x)
      exact Prod.ext (show (0 : A.X 0) = x.1 + -x.1 by simp)
        (Prod.ext (show -x.2.1 = (0 : C.X 0) + -x.2.1 by simp) rfl)
    · intro n x
      show (A.d n 0, 0, ((-(x.2.2 : C.X n)) : EX C (n + 1))) + (0, -x.2.1, 0) =
        ((x.1, 0, 0) : A.X (n + 1) × C.X (n + 1) × EX C (n + 1)) +
          -(show A.X (n + 1) × C.X (n + 1) × EX C (n + 1) from x)
      refine Prod.ext (show A.d n 0 + 0 = x.1 + -x.1 by simp)
        (Prod.ext (show (0 : C.X (n + 1)) + -x.2.1 = 0 + -x.2.1 by simp) ?_)
      show -(x.2.2 : C.X n) + 0 = 0 + -(x.2.2 : C.X n)
      simp
  refine ⟨pathC A C, iotaM A C, piM f, ?_, heq, quasiOfHeq _ heq, ?_⟩
  · intro n a
    show f.toFun n a + 0 + delta C n 0 = f.toFun n a
    rw [delta_zero]
    simp
  · intro n c
    refine ⟨(0, c, 0), ?_⟩
    show f.toFun n 0 + c + delta C n 0 = c
    rw [delta_zero]
    simp


def pairM {A B C D : CochainComplex.{u}} (f : CochainMap A C) (g : CochainMap B C)
    (u₁ : CochainMap D A) (v₁ : CochainMap D B)
    (h : ∀ (n : Nat) (x : D.X n), f.toFun n (u₁.toFun n x) = g.toFun n (v₁.toFun n x)) :
    CochainMap D (strictPullback f g) where
  toFun n x := ⟨(u₁.toFun n x, v₁.toFun n x), h n x⟩
  map_add n x y := Subtype.ext (Prod.ext (u₁.map_add n x y) (v₁.map_add n x y))
  comm_d n x := Subtype.ext (Prod.ext (u₁.comm_d n x) (v₁.comm_d n x))

theorem partTwo (A B C D₁ D₂ : CochainComplex.{u})
       (f : CochainMap A C) (g : CochainMap B C)
       (u₁ : CochainMap D₁ A) (v₁ : CochainMap D₁ B)
       (u₂ : CochainMap D₂ A) (v₂ : CochainMap D₂ B)
      (h1 : MapEq (CochainMap.comp f u₁) (CochainMap.comp g v₁))
      (h2 : MapEq (CochainMap.comp f u₂) (CochainMap.comp g v₂)) :
      ∃ (A' B' : CochainComplex.{u})
        (ιA : CochainMap A A') (f' : CochainMap A' C)
        (ιB : CochainMap B B') (g' : CochainMap B' C)
        (D₁' D₂' : CochainComplex.{u})
        (ιD₁ : CochainMap D₁ D₁') (w₁' : CochainMap D₁' (strictPullback f' g'))
        (ιD₂ : CochainMap D₂ D₂') (w₂' : CochainMap D₂' (strictPullback f' g')),
        MapEq (CochainMap.comp f' ιA) f ∧
        MapEq (CochainMap.comp g' ιB) g ∧
        IsChainHomotopyEquiv ιA ∧ IsChainHomotopyEquiv ιB ∧
        IsDegreewiseSurj f' ∧ IsDegreewiseSurj g' ∧
        IsChainHomotopyEquiv ιD₁ ∧ IsChainHomotopyEquiv ιD₂ ∧
        IsDegreewiseSurj w₁' ∧ IsDegreewiseSurj w₂' ∧
        MapEq (CochainMap.comp (strictPullbackFst f' g') (CochainMap.comp w₁' ιD₁))
          (CochainMap.comp ιA u₁) ∧
        MapEq (CochainMap.comp (strictPullbackSnd f' g') (CochainMap.comp w₁' ιD₁))
          (CochainMap.comp ιB v₁) ∧
        MapEq (CochainMap.comp (strictPullbackFst f' g') (CochainMap.comp w₂' ιD₂))
          (CochainMap.comp ιA u₂) ∧
        MapEq (CochainMap.comp (strictPullbackSnd f' g') (CochainMap.comp w₂' ιD₂))
          (CochainMap.comp ιB v₂) := by
  obtain ⟨A', ιA, f', hfA, heA, -, hsA⟩ := pathOne A C f
  obtain ⟨B', ιB, g', hgB, heB, -, hsB⟩ := pathOne B C g
  have k1 : ∀ (n : Nat) (x : D₁.X n), f'.toFun n ((CochainMap.comp ιA u₁).toFun n x) =
      g'.toFun n ((CochainMap.comp ιB v₁).toFun n x) := by
    intro n x
    have a1 := hfA n (u₁.toFun n x)
    have a2 := hgB n (v₁.toFun n x)
    have a3 := h1 n x
    simp only [CochainMap.comp] at a1 a2 a3 ⊢
    rw [a1, a2, a3]
  have k2 : ∀ (n : Nat) (x : D₂.X n), f'.toFun n ((CochainMap.comp ιA u₂).toFun n x) =
      g'.toFun n ((CochainMap.comp ιB v₂).toFun n x) := by
    intro n x
    have a1 := hfA n (u₂.toFun n x)
    have a2 := hgB n (v₂.toFun n x)
    have a3 := h2 n x
    simp only [CochainMap.comp] at a1 a2 a3 ⊢
    rw [a1, a2, a3]
  obtain ⟨D₁', ιD₁, w₁', hw1, he1, -, hs1⟩ :=
    pathOne D₁ _ (pairM f' g' (CochainMap.comp ιA u₁) (CochainMap.comp ιB v₁) k1)
  obtain ⟨D₂', ιD₂, w₂', hw2, he2, -, hs2⟩ :=
    pathOne D₂ _ (pairM f' g' (CochainMap.comp ιA u₂) (CochainMap.comp ιB v₂) k2)
  refine ⟨A', B', ιA, f', ιB, g', D₁', D₂', ιD₁, w₁', ιD₂, w₂', hfA, hgB, heA, heB, hsA, hsB,
    he1, he2, hs1, hs2, ?_, ?_, ?_, ?_⟩
  · intro n x
    have := hw1 n x
    simp only [CochainMap.comp, strictPullbackFst] at this ⊢
    rw [this]
    rfl
  · intro n x
    have := hw1 n x
    simp only [CochainMap.comp, strictPullbackSnd] at this ⊢
    rw [this]
    rfl
  · intro n x
    have := hw2 n x
    simp only [CochainMap.comp, strictPullbackFst] at this ⊢
    rw [this]
    rfl
  · intro n x
    have := hw2 n x
    simp only [CochainMap.comp, strictPullbackSnd] at this ⊢
    rw [this]
    rfl

theorem partThree (A B C : CochainComplex.{u}) (f : CochainMap A C) (g : CochainMap B C)
    (_hf : IsDegreewiseSurj f) :
      ∃ (H : CochainComplex.{u}) (pA : CochainMap H A) (pB : CochainMap H B)
        (incl : CochainMap (strictPullback f g) H),
        ChainHomotopic (CochainMap.comp f pA) (CochainMap.comp g pB) ∧
        MapEq (CochainMap.comp pA incl) (strictPullbackFst f g) ∧
        MapEq (CochainMap.comp pB incl) (strictPullbackSnd f g) ∧
        IsQuasiIso incl := by
  refine ⟨strictPullback f g, strictPullbackFst f g, strictPullbackSnd f g, CochainMap.id _,
    ⟨fun _ _ => 0, ?_, ?_⟩, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  · intro x
    show (0 : C.X 0) = f.toFun 0 x.1.1 + -g.toFun 0 x.1.2
    rw [x.2]
    simp
  · intro n x
    show C.d n 0 + 0 = f.toFun (n + 1) x.1.1 + -g.toFun (n + 1) x.1.2
    rw [x.2]
    simp
  · intro n
    refine ⟨fun x _ hx => hx, fun y hy => ⟨y, hy, ?_⟩⟩
    cases n with
    | zero =>
      show (strictPullback f g).add 0 y ((strictPullback f g).neg 0 y) = (strictPullback f g).zero 0
      rw [(strictPullback f g).add_comm, (strictPullback f g).neg_add_cancel]
    | succ n =>
      refine ⟨(strictPullback f g).zero n, ?_⟩
      show _ = (strictPullback f g).add (n + 1) y ((strictPullback f g).neg (n + 1) y)
      rw [(strictPullback f g).add_comm, (strictPullback f g).neg_add_cancel]
      exact d_zero _ n

end OMA.X186w7B

theorem OMA.solution : type_of% @OMA.S_mo_239240.main :=
  ⟨OMA.X186w7B.pathOne, OMA.X186w7B.partTwo, OMA.X186w7B.partThree⟩
