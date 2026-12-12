-- Upstream: statements/mo-239240.lean (declaration OMA.S_mo_239240.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_239240
import Mathlib

namespace OMA.P239240
open OMA.S_mo_239240

universe u

instance iAdd (A : CochainComplex.{u}) (n : Nat) : Add (A.X n) := ⟨A.add n⟩
instance iZero (A : CochainComplex.{u}) (n : Nat) : Zero (A.X n) := ⟨A.zero n⟩
instance iNeg (A : CochainComplex.{u}) (n : Nat) : Neg (A.X n) := ⟨A.neg n⟩

instance grp (A : CochainComplex.{u}) (n : Nat) : AddCommGroup (A.X n) where
  add_assoc := A.add_assoc n
  zero_add := A.zero_add n
  add_zero a := by show A.add n a (A.zero n) = a; rw [A.add_comm, A.zero_add]
  add_comm := A.add_comm n
  neg_add_cancel := A.neg_add_cancel n
  nsmul := nsmulRec
  zsmul := zsmulRec

section
variable {A B : CochainComplex.{u}} {n : Nat}

@[simp] theorem add_eq (a b : A.X n) : A.add n a b = a + b := rfl
@[simp] theorem zero_eq : A.zero n = 0 := rfl
@[simp] theorem neg_eq (a : A.X n) : A.neg n a = -a := rfl

def dHom (A : CochainComplex.{u}) (n : Nat) : A.X n →+ A.X (n + 1) :=
  AddMonoidHom.mk' (A.d n) (A.d_add n)

@[simp] theorem d_zero : A.d n 0 = 0 := (dHom A n).map_zero
@[simp] theorem d_neg (a : A.X n) : A.d n (-a) = -A.d n a := (dHom A n).map_neg a
@[simp] theorem d_add' (a b : A.X n) : A.d n (a + b) = A.d n a + A.d n b := A.d_add n a b
@[simp] theorem d_sub (a b : A.X n) : A.d n (a - b) = A.d n a - A.d n b := (dHom A n).map_sub a b

def fHom (f : CochainMap A B) (n : Nat) : A.X n →+ B.X n :=
  AddMonoidHom.mk' (f.toFun n) (f.map_add n)

@[simp] theorem f_zero (f : CochainMap A B) : f.toFun n 0 = 0 := (fHom f n).map_zero
@[simp] theorem f_add (f : CochainMap A B) (a b : A.X n) : f.toFun n (a + b) = f.toFun n a + f.toFun n b :=
  f.map_add n a b
@[simp] theorem f_neg (f : CochainMap A B) (a : A.X n) : f.toFun n (-a) = -f.toFun n a := (fHom f n).map_neg a
end

def W (C : CochainComplex.{u}) : Nat → Type u
  | 0 => PUnit
  | n + 1 => C.X n

instance Winst (C : CochainComplex.{u}) : (n : Nat) → AddCommGroup (W C n)
  | 0 => inferInstanceAs (AddCommGroup PUnit)
  | n + 1 => inferInstanceAs (AddCommGroup (C.X n))

def toW {C : CochainComplex.{u}} {n : Nat} (x : C.X n) : W C (n + 1) := x
def ofW {C : CochainComplex.{u}} {n : Nat} (x : W C (n + 1)) : C.X n := x

@[simp] theorem ofW_toW {C : CochainComplex.{u}} {n : Nat} (x : C.X n) : ofW (toW x) = x := rfl
@[simp] theorem ofW_add {C : CochainComplex.{u}} {n : Nat} (x y : W C (n + 1)) : ofW (x + y) = ofW x + ofW y := rfl
@[simp] theorem ofW_neg {C : CochainComplex.{u}} {n : Nat} (x : W C (n + 1)) : ofW (-x) = -ofW x := rfl
@[simp] theorem ofW_zero {C : CochainComplex.{u}} {n : Nat} : ofW (0 : W C (n + 1)) = 0 := rfl
theorem W_ext {C : CochainComplex.{u}} {n : Nat} {x y : W C (n + 1)} (h : ofW x = ofW y) : x = y := h

def delta (C : CochainComplex.{u}) : (n : Nat) → W C n → C.X n
  | 0, _ => 0
  | n + 1, h => C.d n (ofW h)

theorem delta_add (C : CochainComplex.{u}) : (n : Nat) → (x y : W C n) →
    delta C n (x + y) = delta C n x + delta C n y
  | 0, _, _ => by simp [delta]
  | n + 1, x, y => by simp [delta]

theorem delta_zero (C : CochainComplex.{u}) : (n : Nat) → delta C n 0 = 0
  | 0 => rfl
  | n + 1 => by simp [delta]

theorem d_delta (C : CochainComplex.{u}) : (n : Nat) → (h : W C n) → C.d n (delta C n h) = 0
  | 0, _ => by simp [delta]
  | n + 1, h => by simp only [delta]; exact C.d_sq n _

theorem W0_eq {C : CochainComplex.{u}} (x y : W C 0) : x = y := rfl

/-- Mapping-path complex of f. -/
def MP {A C : CochainComplex.{u}} (f : CochainMap A C) : CochainComplex.{u} where
  X n := A.X n × C.X n × W C n
  zero _ := 0
  add _ a b := a + b
  neg _ a := -a
  add_assoc _ := add_assoc
  zero_add _ := zero_add
  add_comm _ := add_comm
  neg_add_cancel _ := neg_add_cancel
  d n p := (A.d n p.1, C.d n p.2.1, toW (p.2.1 - delta C n p.2.2))
  d_add n p q := by
    refine Prod.ext (A.d_add n _ _) (Prod.ext (C.d_add n _ _) (W_ext ?_))
    simp [delta_add]; abel
  d_sq n p := by
    refine Prod.ext (A.d_sq n _) (Prod.ext (C.d_sq n _) (W_ext ?_))
    show C.d n p.2.1 - C.d n (p.2.1 - delta C n p.2.2) = 0
    simp [d_delta]

def MPi {A C : CochainComplex.{u}} (f : CochainMap A C) : CochainMap A (MP f) where
  toFun _ a := (a, 0, 0)
  map_add n a b := by
    show ((a + b, 0, 0) : A.X n × C.X n × W C n) = (a + b, 0 + 0, 0 + 0)
    simp
  comm_d n a := by
    show ((A.d n a, C.d n 0, toW ((0 : C.X n) - delta C n 0)) : A.X (n + 1) × C.X (n + 1) × W C (n + 1)) =
      (A.d n a, 0, 0)
    refine Prod.ext rfl (Prod.ext (by simp) (W_ext ?_))
    simp [delta_zero]

def MPp {A C : CochainComplex.{u}} (f : CochainMap A C) : CochainMap (MP f) C where
  toFun n p := f.toFun n p.1 + p.2.1
  map_add n p q := by
    obtain ⟨a, x, h⟩ := p
    obtain ⟨b, y, k⟩ := q
    show f.toFun n (a + b) + (x + y) = (f.toFun n a + x) + (f.toFun n b + y)
    simp; abel
  comm_d n p := by
    obtain ⟨a, x, h⟩ := p
    show C.d n (f.toFun n a + x) = f.toFun (n + 1) (A.d n a) + C.d n x
    rw [d_add', f.comm_d]

def MPg {A C : CochainComplex.{u}} (f : CochainMap A C) : CochainMap (MP f) A where
  toFun _ p := p.1
  map_add _ _ _ := rfl
  comm_d _ _ := rfl

theorem fact {A C : CochainComplex.{u}} (f : CochainMap A C) :
    MapEq (CochainMap.comp (MPp f) (MPi f)) f ∧
        IsChainHomotopyEquiv (MPi f) ∧
        IsQuasiIso (MPi f) ∧
        IsDegreewiseSurj (MPp f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n x
    show f.toFun n x + 0 = f.toFun n x
    simp
  · refine ⟨MPg f, ⟨fun _ _ => 0, ?_, ?_⟩, ⟨fun n p => (0, -ofW p.2.2, 0), ?_, ?_⟩⟩
    · intro x; show (0 : A.X 0) = x + -x; simp
    · intro n x; show A.d n 0 + 0 = x + -x; simp
    · intro p
      obtain ⟨a, x, h⟩ := p
      show (((0 : A.X 0), -ofW (toW (x - delta C 0 h)), (0 : W C 0)) : A.X 0 × C.X 0 × W C 0) =
        (a + -a, 0 + -x, 0 + -h)
      refine Prod.ext (by simp) (Prod.ext ?_ (W0_eq _ _))
      simp [delta]
    · intro n p
      obtain ⟨a, x, h⟩ := p
      show ((A.d n 0 + 0, C.d n (-ofW h) + -ofW (toW (x - delta C (n + 1) h)),
          toW (-ofW h - delta C n 0) + 0) : A.X (n + 1) × C.X (n + 1) × W C (n + 1)) =
        (a + -a, 0 + -x, 0 + -h)
      refine Prod.ext (by simp) (Prod.ext ?_ (W_ext ?_))
      · simp [delta] <;> abel
      · simp [delta_zero]
  · intro n
    refine ⟨?_, ?_⟩
    · intro x _ hb
      cases n with
      | zero =>
        exact congrArg (fun q : A.X 0 × C.X 0 × W C 0 => q.1) hb
      | succ m =>
        obtain ⟨y, hy⟩ := hb
        exact ⟨y.1, congrArg (fun q : A.X (m + 1) × C.X (m + 1) × W C (m + 1) => q.1) hy⟩
    · intro y hy
      obtain ⟨a, x, h⟩ := y
      have h1 : A.d n a = 0 := congrArg (fun q : A.X (n + 1) × C.X (n + 1) × W C (n + 1) => q.1) hy
      have h3 : ofW (toW (x - delta C n h)) = ofW (0 : W C (n + 1)) :=
        congrArg (fun q : A.X (n + 1) × C.X (n + 1) × W C (n + 1) => ofW q.2.2) hy
      simp only [ofW_toW, ofW_zero] at h3
      refine ⟨a, h1, ?_⟩
      cases n with
      | zero =>
        show ((a + -a, 0 + -x, 0 + -h) : A.X 0 × C.X 0 × W C 0) = (0, 0, 0)
        refine Prod.ext (by simp) (Prod.ext ?_ (W0_eq _ _))
        simp [delta] at h3; simp [h3]
      | succ m =>
        refine ⟨(0, -ofW h, 0), ?_⟩
        show ((A.d m 0, C.d m (-ofW h), toW (-ofW h - delta C m 0)) : A.X (m + 1) × C.X (m + 1) × W C (m + 1)) =
          (a + -a, 0 + -x, 0 + -h)
        refine Prod.ext (by simp) (Prod.ext ?_ (W_ext ?_))
        · simp [delta] at h3 ⊢; rw [sub_eq_zero] at h3; rw [h3]
        · simp [delta_zero]
  · intro n y
    exact ⟨(0, y, 0), by show f.toFun n 0 + y = y; simp⟩

def lift {A B C D : CochainComplex.{u}} (f : CochainMap A C) (g : CochainMap B C)
    (u : CochainMap D A) (v : CochainMap D B)
    (h : MapEq (CochainMap.comp f u) (CochainMap.comp g v)) : CochainMap D (strictPullback f g) where
  toFun n x := ⟨(u.toFun n x, v.toFun n x), h n x⟩
  map_add n x y := Subtype.ext (Prod.ext (u.map_add n x y) (v.map_add n x y))
  comm_d n x := Subtype.ext (Prod.ext (u.comm_d n x) (v.comm_d n x))

theorem main_proof : type_of% @OMA.S_mo_239240.main := by
  refine ⟨fun A C f => ⟨MP f, MPi f, MPp f, fact f⟩, ?_, ?_⟩
  · intro A B C D₁ D₂ f g u₁ v₁ u₂ v₂ h₁ h₂
    obtain ⟨fa1, fa2, -, fa4⟩ := fact f
    obtain ⟨fb1, fb2, -, fb4⟩ := fact g
    have k : ∀ (D : CochainComplex) (uu : CochainMap D A) (vv : CochainMap D B),
        MapEq (CochainMap.comp f uu) (CochainMap.comp g vv) →
        MapEq (CochainMap.comp (MPp f) (CochainMap.comp (MPi f) uu))
          (CochainMap.comp (MPp g) (CochainMap.comp (MPi g) vv)) := by
      intro D uu vv hh n x
      exact (fa1 n _).trans ((hh n x).trans (fb1 n _).symm)
    let w₁ := lift (MPp f) (MPp g) _ _ (k D₁ u₁ v₁ h₁)
    let w₂ := lift (MPp f) (MPp g) _ _ (k D₂ u₂ v₂ h₂)
    obtain ⟨e1, e2, -, e4⟩ := fact w₁
    obtain ⟨d1, d2, -, d4⟩ := fact w₂
    refine ⟨MP f, MP g, MPi f, MPp f, MPi g, MPp g, MP w₁, MP w₂, MPi w₁, MPp w₁, MPi w₂, MPp w₂,
      fa1, fb1, fa2, fb2, fa4, fb4, e2, d2, e4, d4, ?_, ?_, ?_, ?_⟩
    · intro n x; exact congrArg (fun p => p.1.1) (e1 n x)
    · intro n x; exact congrArg (fun p => p.1.2) (e1 n x)
    · intro n x; exact congrArg (fun p => p.1.1) (d1 n x)
    · intro n x; exact congrArg (fun p => p.1.2) (d1 n x)
  · intro A B C f g _
    refine ⟨strictPullback f g, strictPullbackFst f g, strictPullbackSnd f g, CochainMap.id _,
      ⟨fun _ _ => 0, ?_, ?_⟩, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    · intro x; show (0 : C.X 0) = f.toFun 0 x.1.1 + -g.toFun 0 x.1.2; rw [x.2]; simp
    · intro n x
      show C.d n 0 + 0 = f.toFun (n + 1) x.1.1 + -g.toFun (n + 1) x.1.2
      rw [x.2]; simp
    · intro n
      refine ⟨fun x _ hb => hb, fun y _ => ⟨y, ‹_›, ?_⟩⟩
      cases n with
      | zero => exact add_neg_cancel y
      | succ m => exact ⟨0, by show (strictPullback f g).d m 0 = y + -y; simp⟩

end OMA.P239240

theorem OMA.solution : type_of% @OMA.S_mo_239240.main := OMA.P239240.main_proof
