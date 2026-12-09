import OMAStatements.S_mo_96788

namespace MO96788Proof

open scoped TensorProduct
open OMA.S_mo_96788

/-! ### Part 1: Finite group `G = Heis(𝔽₄) ⋊ (S₃ × C₂)` of order 768 -/

inductive F4 : Type
  | z0 | z1 | z2 | z3
  deriving DecidableEq

namespace F4

def toFin : F4 → Fin 4
  | z0 => 0 | z1 => 1 | z2 => 2 | z3 => 3

def ofFin : Fin 4 → F4
  | ⟨0, _⟩ => z0 | ⟨1, _⟩ => z1 | ⟨2, _⟩ => z2 | ⟨3, _⟩ => z3

instance : Fintype F4 :=
  Fintype.ofEquiv (Fin 4)
    { toFun := ofFin
      invFun := toFin
      left_inv := by decide
      right_inv := fun x => by cases x <;> rfl }

def add : F4 → F4 → F4
  | z0, x => x
  | x, z0 => x
  | z1, z1 => z0 | z2, z2 => z0 | z3, z3 => z0
  | z1, z2 => z3 | z2, z1 => z3
  | z1, z3 => z2 | z3, z1 => z2
  | z2, z3 => z1 | z3, z2 => z1

def mul : F4 → F4 → F4
  | z0, _ => z0 | _, z0 => z0
  | z1, x => x  | x, z1 => x
  | z2, z2 => z3 | z2, z3 => z1 | z3, z2 => z1 | z3, z3 => z2

def frob : F4 → F4
  | z0 => z0 | z1 => z1 | z2 => z3 | z3 => z2

def nsmulF4 : ℕ → F4 → F4
  | 0, _ => z0
  | n + 1, x => add (nsmulF4 n x) x

def zsmulF4 : ℤ → F4 → F4
  | Int.ofNat n, x => nsmulF4 n x
  | Int.negSucc n, x => nsmulF4 (n + 1) x

instance : CommRing F4 where
  zero := z0
  one := z1
  add := add
  neg := id
  mul := mul
  sub := add
  nsmul := nsmulF4
  zsmul := zsmulF4
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  neg_add_cancel := by decide
  sub_eq_add_neg := fun _ _ => rfl
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide

lemma z0_eq_zero : z0 = (0 : F4) := rfl
lemma add_self (x : F4) : x + x = 0 := by cases x <;> rfl
lemma frob_add (x y : F4) : frob (x + y) = frob x + frob y := by cases x <;> cases y <;> rfl
lemma frob_mul (x y : F4) : frob (x * y) = frob x * frob y := by cases x <;> cases y <;> rfl
lemma frob_frob (x : F4) : frob (frob x) = x := by cases x <;> rfl
lemma z2_mul_z2 : (z2 : F4) * z2 = z3 := rfl
lemma z2_cube (x : F4) : (z2 : F4) * (z2 * (z2 * x)) = x := by cases x <;> rfl
lemma z3_cube (x : F4) : (z3 : F4) * (z3 * (z3 * x)) = x := by cases x <;> rfl
lemma frob_z2_mul (x : F4) : frob (z2 * x) = z2 * (z2 * frob x) := by cases x <;> rfl
lemma frob_z3_mul (x : F4) : frob (z3 * x) = z3 * (z3 * frob x) := by cases x <;> rfl

end F4

structure HeisF4 : Type where
  u : F4
  v : F4
  w : F4
  deriving DecidableEq

instance : Fintype HeisF4 :=
  Fintype.ofEquiv (F4 × F4 × F4)
    { toFun := fun ⟨u, v, w⟩ => ⟨u, v, w⟩
      invFun := fun ⟨u, v, w⟩ => ⟨u, v, w⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

namespace HeisF4

lemma ext' {x y : HeisF4} (hu : x.u = y.u) (hv : x.v = y.v) (hw : x.w = y.w) : x = y := by
  cases x; cases y; simp_all

instance : Group HeisF4 where
  one := ⟨0, 0, 0⟩
  mul x y := ⟨x.u + y.u, x.v + y.v, x.w + y.w + x.u * y.v⟩
  inv x := ⟨x.u, x.v, x.w + x.u * x.v⟩
  mul_assoc x y z := by
    apply ext'
    · change x.u + y.u + z.u = x.u + (y.u + z.u); ring
    · change x.v + y.v + z.v = x.v + (y.v + z.v); ring
    · change x.w + y.w + x.u * y.v + z.w + (x.u + y.u) * z.v =
        x.w + (y.w + z.w + y.u * z.v) + x.u * (y.v + z.v); ring
  one_mul x := by
    apply ext'
    · change 0 + x.u = x.u; ring
    · change 0 + x.v = x.v; ring
    · change 0 + x.w + 0 * x.v = x.w; ring
  mul_one x := by
    apply ext'
    · change x.u + 0 = x.u; ring
    · change x.v + 0 = x.v; ring
    · change x.w + 0 + x.u * 0 = x.w; ring
  inv_mul_cancel x := by
    apply ext'
    · exact F4.add_self _
    · exact F4.add_self _
    · change x.w + x.u * x.v + x.w + x.u * x.v = 0
      have h1 : x.w + x.u * x.v + x.w + x.u * x.v = (x.w + x.w) + (x.u * x.v + x.u * x.v) := by
        ring
      rw [h1, F4.add_self, F4.add_self, add_zero]

def actTau (p : HeisF4) : HeisF4 :=
  ⟨p.v, p.u, p.w + p.u * p.v⟩

def actFrob (p : HeisF4) : HeisF4 :=
  ⟨F4.frob p.u, F4.frob p.v, F4.frob p.w⟩

def actScl (p : HeisF4) : HeisF4 :=
  ⟨F4.z2 * p.u, F4.z2 * p.v, F4.z3 * p.w⟩

lemma actTau_mul (x y : HeisF4) : actTau (x * y) = actTau x * actTau y := by
  apply ext'
  · rfl
  · rfl
  · change (x.w + y.w + x.u * y.v) + (x.u + y.u) * (x.v + y.v) =
      (x.w + x.u * x.v) + (y.w + y.u * y.v) + x.v * y.u
    have h1 : (x.w + y.w + x.u * y.v) + (x.u + y.u) * (x.v + y.v) =
        ((x.w + x.u * x.v) + (y.w + y.u * y.v) + x.v * y.u) + (x.u * y.v + x.u * y.v) := by ring
    rw [h1, F4.add_self, add_zero]

lemma actFrob_mul (x y : HeisF4) : actFrob (x * y) = actFrob x * actFrob y := by
  apply ext'
  · exact F4.frob_add _ _
  · exact F4.frob_add _ _
  · change F4.frob (x.w + y.w + x.u * y.v) = _
    rw [F4.frob_add, F4.frob_add, F4.frob_mul]; rfl

lemma actScl_mul (x y : HeisF4) : actScl (x * y) = actScl x * actScl y := by
  apply ext'
  · change F4.z2 * (x.u + y.u) = F4.z2 * x.u + F4.z2 * y.u; ring
  · change F4.z2 * (x.v + y.v) = F4.z2 * x.v + F4.z2 * y.v; ring
  · change F4.z3 * (x.w + y.w + x.u * y.v) =
      F4.z3 * x.w + F4.z3 * y.w + (F4.z2 * x.u) * (F4.z2 * y.v)
    have h1 : (F4.z2 * x.u) * (F4.z2 * y.v) = (F4.z2 * F4.z2) * (x.u * y.v) := by ring
    rw [h1, F4.z2_mul_z2]; ring

lemma actTau_involution (p : HeisF4) : actTau (actTau p) = p := by
  apply ext'
  · rfl
  · rfl
  · change p.w + p.u * p.v + p.v * p.u = p.w
    have h1 : p.w + p.u * p.v + p.v * p.u = p.w + (p.u * p.v + p.u * p.v) := by ring
    rw [h1, F4.add_self, add_zero]

lemma actFrob_involution (p : HeisF4) : actFrob (actFrob p) = p := by
  apply ext' <;> exact F4.frob_frob _

lemma actScl_cube (p : HeisF4) : actScl (actScl (actScl p)) = p := by
  apply ext'
  · exact F4.z2_cube p.u
  · exact F4.z2_cube p.v
  · exact F4.z3_cube p.w

lemma actTau_frob (p : HeisF4) : actTau (actFrob p) = actFrob (actTau p) := by
  apply ext'
  · rfl
  · rfl
  · change F4.frob p.w + F4.frob p.u * F4.frob p.v = F4.frob (p.w + p.u * p.v)
    rw [F4.frob_add, F4.frob_mul]

lemma actTau_scl (p : HeisF4) : actTau (actScl p) = actScl (actTau p) := by
  apply ext'
  · rfl
  · rfl
  · change F4.z3 * p.w + (F4.z2 * p.u) * (F4.z2 * p.v) = F4.z3 * (p.w + p.u * p.v)
    have h1 : (F4.z2 * p.u) * (F4.z2 * p.v) = (F4.z2 * F4.z2) * (p.u * p.v) := by ring
    rw [h1, F4.z2_mul_z2]; ring

lemma actFrob_scl (p : HeisF4) : actFrob (actScl p) = actScl (actScl (actFrob p)) := by
  apply ext'
  · exact F4.frob_z2_mul p.u
  · exact F4.frob_z2_mul p.v
  · exact F4.frob_z3_mul p.w

end HeisF4

structure QGrp : Type where
  s : Fin 3
  f : Bool
  t : Bool
  deriving DecidableEq

instance : Fintype QGrp :=
  Fintype.ofEquiv (Fin 3 × Bool × Bool)
    { toFun := fun ⟨s, f, t⟩ => ⟨s, f, t⟩
      invFun := fun ⟨s, f, t⟩ => ⟨s, f, t⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

namespace QGrp

def qOne : QGrp := ⟨0, false, false⟩

def qMul (x y : QGrp) : QGrp :=
  ⟨x.s + (if x.f then -y.s else y.s), xor x.f y.f, xor x.t y.t⟩

def qInv (x : QGrp) : QGrp :=
  ⟨if x.f then x.s else -x.s, x.f, x.t⟩

instance : Group QGrp where
  one := qOne
  mul := qMul
  inv := qInv
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

def act (q : QGrp) (p : HeisF4) : HeisF4 :=
  let p1 := if q.t then HeisF4.actTau p else p
  let p2 := if q.f then HeisF4.actFrob p1 else p1
  match q.s with
  | ⟨0, _⟩ => p2
  | ⟨1, _⟩ => HeisF4.actScl p2
  | ⟨2, _⟩ => HeisF4.actScl (HeisF4.actScl p2)

lemma act_mul (q : QGrp) (x y : HeisF4) : act q (x * y) = act q x * act q y := by
  rcases q with ⟨⟨s, hs⟩, f, t⟩
  have h1 : (if t then HeisF4.actTau (x * y) else x * y) =
      (if t then HeisF4.actTau x else x) * (if t then HeisF4.actTau y else y) := by
    cases t <;> simp [HeisF4.actTau_mul]
  have h2 : ∀ a b : HeisF4, (if f then HeisF4.actFrob (a * b) else a * b) =
      (if f then HeisF4.actFrob a else a) * (if f then HeisF4.actFrob b else b) := by
    intro a b; cases f <;> simp [HeisF4.actFrob_mul]
  dsimp only [act]
  rw [h1, h2]
  match s, hs with
  | 0, _ => rfl
  | 1, _ => exact HeisF4.actScl_mul _ _
  | 2, _ => rw [HeisF4.actScl_mul, HeisF4.actScl_mul]

lemma act_one (p : HeisF4) : act 1 p = p := rfl

lemma act_act (q₁ q₂ : QGrp) (p : HeisF4) : act q₁ (act q₂ p) = act (q₁ * q₂) p := by
  have htf := HeisF4.actTau_frob
  have hts := HeisF4.actTau_scl
  have hfs := HeisF4.actFrob_scl
  have htt := HeisF4.actTau_involution
  have hff := HeisF4.actFrob_involution
  have hsss := HeisF4.actScl_cube
  have hn0 : -(0 : Fin 3) = ⟨0, by decide⟩ := rfl
  have hn1 : -(1 : Fin 3) = ⟨2, by decide⟩ := rfl
  have hn2 : -(2 : Fin 3) = ⟨1, by decide⟩ := rfl
  rcases q₁ with ⟨s₁, f₁, t₁⟩
  rcases q₂ with ⟨s₂, f₂, t₂⟩
  fin_cases s₁ <;> fin_cases s₂ <;> cases f₁ <;> cases f₂ <;> cases t₁ <;> cases t₂ <;>
    simp [act, HMul.hMul, Mul.mul, qMul, hn0, hn1, hn2, htf, hts, hfs, htt, hff, hsss]

end QGrp

structure G : Type where
  p : HeisF4
  q : QGrp
  deriving DecidableEq

instance : Fintype G :=
  Fintype.ofEquiv (HeisF4 × QGrp)
    { toFun := fun ⟨p, q⟩ => ⟨p, q⟩
      invFun := fun ⟨p, q⟩ => ⟨p, q⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

namespace G

lemma ext' {x y : G} (hp : x.p = y.p) (hq : x.q = y.q) : x = y := by
  cases x; cases y; simp_all

lemma act_one_heis (q : QGrp) : QGrp.act q 1 = 1 := by
  have := QGrp.act_mul q 1 1
  rw [mul_one] at this
  exact mul_left_cancel (this.symm.trans (mul_one _).symm)

instance : Group G where
  one := ⟨1, 1⟩
  mul x y := ⟨x.p * QGrp.act x.q y.p, x.q * y.q⟩
  inv x := ⟨QGrp.act x.q⁻¹ x.p⁻¹, x.q⁻¹⟩
  mul_assoc x y z := by
    apply ext'
    · change x.p * QGrp.act x.q y.p * QGrp.act (x.q * y.q) z.p =
        x.p * QGrp.act x.q (y.p * QGrp.act y.q z.p)
      rw [QGrp.act_mul, mul_assoc, QGrp.act_act]
    · exact mul_assoc _ _ _
  one_mul x := by
    apply ext'
    · change 1 * QGrp.act 1 x.p = x.p; rw [QGrp.act_one, one_mul]
    · exact one_mul _
  mul_one x := by
    apply ext'
    · change x.p * QGrp.act x.q 1 = x.p; rw [act_one_heis, mul_one]
    · exact mul_one _
  inv_mul_cancel x := by
    apply ext'
    · change QGrp.act x.q⁻¹ x.p⁻¹ * QGrp.act x.q⁻¹ x.p = 1
      rw [← QGrp.act_mul, inv_mul_cancel, act_one_heis]
    · exact inv_mul_cancel _

def a : G := ⟨⟨.z1, .z0, .z0⟩, 1⟩
def b : G := ⟨1, ⟨0, true, false⟩⟩
def y : G := ⟨⟨.z0, .z1, .z0⟩, 1⟩
def z : G := ⟨⟨.z0, .z0, .z2⟩, 1⟩
def tauEl : G := ⟨1, ⟨0, false, true⟩⟩
def sclEl : G := ⟨1, ⟨1, false, false⟩⟩
def wEl : G := ⟨⟨.z2, .z0, .z0⟩, 1⟩

lemma a_sq : a * a = 1 := by decide
lemma b_sq : b * b = 1 := by decide
lemma a_comm_b : a * b = b * a := by decide
lemma a_comm_z : a * z = z * a := by decide
lemma a_not_comm_y : a * y ≠ y * a := by decide
lemma b_not_comm_z : b * z ≠ z * b := by decide
lemma tau_conj_a : tauEl * a * tauEl⁻¹ = y := by decide
lemma b_comm_wEl : b * wEl * b⁻¹ * wEl⁻¹ = a := by decide
lemma ab_comm_wEl : (a * b) * wEl * (a * b)⁻¹ * wEl⁻¹ = a := by decide
lemma a_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right a_sq
lemma b_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right b_sq

def F1 : Subgroup G where
  carrier := {g : G | g.q.t = false}
  one_mem' := rfl
  mul_mem' := fun {x y} hx hy => by
    show xor x.q.t y.q.t = false
    rw [hx, hy]; rfl
  inv_mem' := fun {x} hx => hx

instance instNormalF1 : F1.Normal where
  conj_mem g hg h := by
    show xor (xor h.q.t g.q.t) h.q.t = false
    have : g.q.t = false := hg
    rw [this]; cases h.q.t <;> rfl

lemma a_mem_F1 : a ∈ F1 := rfl
lemma b_mem_F1 : b ∈ F1 := rfl
def aF1 : F1 := ⟨a, a_mem_F1⟩
def bF1 : F1 := ⟨b, b_mem_F1⟩

def NSub : Subgroup F1 where
  carrier := {x : F1 | x.1.p.v = 0 ∧ x.1.q = 1}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := fun {x y} ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => by
    refine ⟨?_, ?_⟩
    · change x.1.p.v + (QGrp.act x.1.q y.1.p).v = 0
      rw [hx2, QGrp.act_one, hx1, hy1, add_zero]
    · change x.1.q * y.1.q = 1
      rw [hx2, hy2, mul_one]
  inv_mem' := fun {x} ⟨hx1, hx2⟩ => by
    refine ⟨?_, ?_⟩
    · change (QGrp.act x.1.q⁻¹ x.1.p⁻¹).v = 0
      rw [hx2, inv_one, QGrp.act_one]; exact hx1
    · change x.1.q⁻¹ = 1
      rw [hx2, inv_one]

lemma act_v_zero_of_t_false (q : QGrp) (hq : q.t = false) (p : HeisF4) (hp : p.v = 0) :
    (QGrp.act q p).v = 0 := by
  rcases q with ⟨s, f, t⟩
  simp only at hq; subst hq
  fin_cases s <;> cases f <;>
    simp [QGrp.act, HeisF4.actFrob, HeisF4.actScl, hp, F4.frob, F4.z0_eq_zero]

instance instNormalNSub : NSub.Normal where
  conj_mem x hx h := by
    rcases hx with ⟨hxv, hxq⟩
    have hht : h.1.q.t = false := h.2
    refine ⟨?_, ?_⟩
    · change (h.1.p * QGrp.act h.1.q x.1.p *
        QGrp.act (h.1.q * x.1.q) (QGrp.act h.1.q⁻¹ h.1.p⁻¹)).v = 0
      rw [hxq, mul_one, QGrp.act_act, mul_inv_cancel, QGrp.act_one]
      have hqv : (QGrp.act h.1.q x.1.p).v = 0 := act_v_zero_of_t_false h.1.q hht x.1.p hxv
      change h.1.p.v + (QGrp.act h.1.q x.1.p).v + h.1.p.v = 0
      rw [hqv, add_zero, F4.add_self]
    · change h.1.q * x.1.q * h.1.q⁻¹ = 1
      rw [hxq, mul_one, mul_inv_cancel]

lemma NSub_comm (x y : NSub) : x * y = y * x := by
  apply Subtype.ext; apply Subtype.ext; apply G.ext'
  · rcases x.2 with ⟨hxv, hxq⟩
    rcases y.2 with ⟨hyv, hyq⟩
    change x.1.1.p * QGrp.act x.1.1.q y.1.1.p = y.1.1.p * QGrp.act y.1.1.q x.1.1.p
    rw [hxq, hyq, QGrp.act_one, QGrp.act_one]
    apply HeisF4.ext'
    · exact add_comm _ _
    · exact add_comm _ _
    · change x.1.1.p.w + y.1.1.p.w + x.1.1.p.u * y.1.1.p.v =
        y.1.1.p.w + x.1.1.p.w + y.1.1.p.u * x.1.1.p.v
      rw [hxv, hyv, mul_zero, mul_zero, add_zero, add_zero, add_comm]
  · rcases x.2 with ⟨_, hxq⟩; rcases y.2 with ⟨_, hyq⟩
    change x.1.1.q * y.1.1.q = y.1.1.q * x.1.1.q
    rw [hxq, hyq]

lemma aF1_mem_NSub : aF1 ∈ NSub := ⟨rfl, rfl⟩

lemma mem_y_of_mem_a {M : Subgroup G} [M.Normal] (ha : a ∈ M) : y ∈ M := by
  rw [← tau_conj_a]; exact Subgroup.Normal.conj_mem ‹_› a ha tauEl

lemma mem_a_of_mem_b {M : Subgroup G} [M.Normal] (hb : b ∈ M) : a ∈ M := by
  rw [← b_comm_wEl]
  have h1 : wEl * b⁻¹ * wEl⁻¹ ∈ M := Subgroup.Normal.conj_mem ‹_› b⁻¹ (M.inv_mem hb) wEl
  have h2 : b * (wEl * b⁻¹ * wEl⁻¹) ∈ M := M.mul_mem hb h1
  convert h2 using 1; group

lemma mem_a_of_mem_ab {M : Subgroup G} [M.Normal] (hab : a * b ∈ M) : a ∈ M := by
  rw [← ab_comm_wEl]
  have h1 : wEl * (a * b)⁻¹ * wEl⁻¹ ∈ M := Subgroup.Normal.conj_mem ‹_› _ (M.inv_mem hab) wEl
  have h2 : (a * b) * (wEl * (a * b)⁻¹ * wEl⁻¹) ∈ M := M.mul_mem hab h1
  convert h2 using 1; group

lemma q_nontrivial_act_mod_Z (q : QGrp) (hq : q ≠ 1) :
    ∃ p : HeisF4, (QGrp.act q p).u ≠ p.u ∨ (QGrp.act q p).v ≠ p.v := by
  rcases q with ⟨s, f, t⟩
  fin_cases s <;> cases f <;> cases t
  · exact absurd rfl hq
  · exact ⟨⟨.z1, .z0, .z0⟩, Or.inl (by decide)⟩
  · exact ⟨⟨.z2, .z0, .z0⟩, Or.inl (by decide)⟩
  · exact ⟨⟨.z1, .z0, .z0⟩, Or.inl (by decide)⟩
  · exact ⟨⟨.z1, .z0, .z0⟩, Or.inl (by decide)⟩
  · exact ⟨⟨.z1, .z0, .z0⟩, Or.inl (by decide)⟩
  · exact ⟨⟨.z1, .z0, .z0⟩, Or.inl (by decide)⟩
  · exact ⟨⟨.z1, .z0, .z0⟩, Or.inl (by decide)⟩
  · exact ⟨⟨.z1, .z0, .z0⟩, Or.inl (by decide)⟩
  · exact ⟨⟨.z1, .z0, .z0⟩, Or.inl (by decide)⟩
  · exact ⟨⟨.z1, .z0, .z0⟩, Or.inl (by decide)⟩
  · exact ⟨⟨.z1, .z0, .z0⟩, Or.inl (by decide)⟩

lemma mem_z_of_mem_center {M : Subgroup G} [M.Normal] {w : F4} (hw : w ≠ 0)
    (hm : (⟨⟨0, 0, w⟩, 1⟩ : G) ∈ M) : z ∈ M := by
  cases w with
  | z0 => exact absurd rfl hw
  | z1 =>
    have h1 : sclEl * (⟨⟨.z0, .z0, .z1⟩, 1⟩ : G) * sclEl⁻¹ ∈ M :=
      Subgroup.Normal.conj_mem ‹_› _ hm sclEl
    have h2 : sclEl * (sclEl * (⟨⟨.z0, .z0, .z1⟩, 1⟩ : G) * sclEl⁻¹) * sclEl⁻¹ ∈ M :=
      Subgroup.Normal.conj_mem ‹_› _ h1 sclEl
    have heq : sclEl * (sclEl * (⟨⟨.z0, .z0, .z1⟩, 1⟩ : G) * sclEl⁻¹) * sclEl⁻¹ = z := by decide
    rwa [heq] at h2
  | z2 => exact hm
  | z3 =>
    have h1 : sclEl * (⟨⟨.z0, .z0, .z3⟩, 1⟩ : G) * sclEl⁻¹ ∈ M :=
      Subgroup.Normal.conj_mem ‹_› _ hm sclEl
    have heq : sclEl * (⟨⟨.z0, .z0, .z3⟩, 1⟩ : G) * sclEl⁻¹ = z := by decide
    rwa [heq] at h1

lemma mem_z_of_mem_P {M : Subgroup G} [M.Normal] {p : HeisF4} (hp : p ≠ 1)
    (hm : (⟨p, 1⟩ : G) ∈ M) : z ∈ M := by
  rcases p with ⟨u, v, w⟩
  by_cases hu : u ≠ 0
  · have hcomm : (⟨⟨u, v, w⟩, 1⟩ : G) * (y * (⟨⟨u, v, w⟩, 1⟩ : G)⁻¹ * y⁻¹) ∈ M :=
      M.mul_mem hm (Subgroup.Normal.conj_mem ‹_› _ (M.inv_mem hm) y)
    have hval : (⟨⟨u, v, w⟩, 1⟩ : G) * (y * (⟨⟨u, v, w⟩, 1⟩ : G)⁻¹ * y⁻¹) =
        ⟨⟨0, 0, u⟩, 1⟩ := by
      cases u <;> cases v <;> cases w <;> decide
    rw [hval] at hcomm
    exact mem_z_of_mem_center hu hcomm
  · push Not at hu; subst hu
    by_cases hv : v ≠ 0
    · have hcomm : (⟨⟨0, v, w⟩, 1⟩ : G) * (a * (⟨⟨0, v, w⟩, 1⟩ : G)⁻¹ * a⁻¹) ∈ M :=
        M.mul_mem hm (Subgroup.Normal.conj_mem ‹_› _ (M.inv_mem hm) a)
      have hval : (⟨⟨0, v, w⟩, 1⟩ : G) * (a * (⟨⟨0, v, w⟩, 1⟩ : G)⁻¹ * a⁻¹) =
          ⟨⟨0, 0, v⟩, 1⟩ := by
        cases v <;> cases w <;> decide
      rw [hval] at hcomm
      exact mem_z_of_mem_center hv hcomm
    · push Not at hv; subst hv
      have hw : w ≠ 0 := fun h => hp (by subst h; rfl)
      exact mem_z_of_mem_center hw hm

lemma mem_z_of_nontrivial {M : Subgroup G} [M.Normal] (hM : M ≠ ⊥) : z ∈ M := by
  have ⟨g, hgM, hg1⟩ : ∃ g ∈ M, g ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hM
    exact eq_bot_iff.mpr (fun x hx => hall x hx)
  rcases g with ⟨p₀, q₀⟩
  by_cases hq : q₀ = 1
  · subst hq
    have hp : p₀ ≠ 1 := fun h => hg1 (by subst h; rfl)
    exact mem_z_of_mem_P hp hgM
  · obtain ⟨p, hp⟩ := q_nontrivial_act_mod_Z q₀ hq
    let gp : G := ⟨p, 1⟩
    have hcomm : (⟨p₀, q₀⟩ : G) * (gp * (⟨p₀, q₀⟩ : G)⁻¹ * gp⁻¹) ∈ M :=
      M.mul_mem hgM (Subgroup.Normal.conj_mem ‹_› _ (M.inv_mem hgM) gp)
    have hq_one : ((⟨p₀, q₀⟩ : G) * (gp * (⟨p₀, q₀⟩ : G)⁻¹ * gp⁻¹)).q = 1 := by
      change q₀ * (1 * q₀⁻¹ * (1 : QGrp)⁻¹) = 1
      simp
    have hcp_eq : ((⟨p₀, q₀⟩ : G) * (gp * (⟨p₀, q₀⟩ : G)⁻¹ * gp⁻¹)).p =
        p₀ * QGrp.act q₀ p * p₀⁻¹ * p⁻¹ := by
      have h1 : (⟨p₀, q₀⟩ : G)⁻¹ = ⟨QGrp.act q₀⁻¹ p₀⁻¹, q₀⁻¹⟩ := rfl
      have h2 : gp⁻¹ = ⟨p⁻¹, 1⟩ := by
        change (⟨QGrp.act (1 : QGrp)⁻¹ p⁻¹, (1 : QGrp)⁻¹⟩ : G) = ⟨p⁻¹, 1⟩
        rw [inv_one, QGrp.act_one]
      have h3 : gp * (⟨p₀, q₀⟩ : G)⁻¹ = ⟨p * QGrp.act q₀⁻¹ p₀⁻¹, q₀⁻¹⟩ := by
        rw [h1]
        change (⟨p * QGrp.act 1 (QGrp.act q₀⁻¹ p₀⁻¹), 1 * q₀⁻¹⟩ : G) = _
        rw [QGrp.act_one, one_mul]
      have h4 : gp * (⟨p₀, q₀⟩ : G)⁻¹ * gp⁻¹ =
          ⟨p * QGrp.act q₀⁻¹ p₀⁻¹ * QGrp.act q₀⁻¹ p⁻¹, q₀⁻¹⟩ := by
        rw [h3, h2]
        change (⟨p * QGrp.act q₀⁻¹ p₀⁻¹ * QGrp.act q₀⁻¹ p⁻¹, q₀⁻¹ * 1⟩ : G) = _
        rw [mul_one]
      rw [h4]
      change p₀ * QGrp.act q₀ (p * QGrp.act q₀⁻¹ p₀⁻¹ * QGrp.act q₀⁻¹ p⁻¹) = _
      rw [QGrp.act_mul, QGrp.act_mul, QGrp.act_act, QGrp.act_act, mul_inv_cancel, QGrp.act_one,
        QGrp.act_one]
      simp only [mul_assoc]
    set c := (⟨p₀, q₀⟩ : G) * (gp * (⟨p₀, q₀⟩ : G)⁻¹ * gp⁻¹) with hc_def
    have hc_eq : c = ⟨c.p, 1⟩ := G.ext' rfl hq_one
    rw [hc_eq] at hcomm
    have hcp_ne : c.p ≠ 1 := by
      intro hcp
      have hu_eq : c.p.u = 0 := by rw [hcp]; rfl
      have hv_eq : c.p.v = 0 := by rw [hcp]; rfl
      have hcu : c.p.u = (QGrp.act q₀ p).u + p.u := by
        rw [hc_def, hcp_eq]
        change p₀.u + (QGrp.act q₀ p).u + p₀.u + p.u = (QGrp.act q₀ p).u + p.u
        have h : p₀.u + (QGrp.act q₀ p).u + p₀.u + p.u =
            (p₀.u + p₀.u) + ((QGrp.act q₀ p).u + p.u) := by ring
        rw [h, F4.add_self, zero_add]
      have hcv : c.p.v = (QGrp.act q₀ p).v + p.v := by
        rw [hc_def, hcp_eq]
        change p₀.v + (QGrp.act q₀ p).v + p₀.v + p.v = (QGrp.act q₀ p).v + p.v
        have h : p₀.v + (QGrp.act q₀ p).v + p₀.v + p.v =
            (p₀.v + p₀.v) + ((QGrp.act q₀ p).v + p.v) := by ring
        rw [h, F4.add_self, zero_add]
      rcases hp with hpu | hpv
      · apply hpu
        rw [hcu] at hu_eq
        have := congrArg (· + p.u) hu_eq
        simp only [add_assoc, F4.add_self, add_zero, zero_add] at this
        exact this
      · apply hpv
        rw [hcv] at hv_eq
        have := congrArg (· + p.v) hv_eq
        simp only [add_assoc, F4.add_self, add_zero, zero_add] at this
        exact this
    exact mem_z_of_mem_P hcp_ne hcomm

end G

/-! ### Part 2: Drinfeld twist `Twisted Γ` and `IsLowerSemisolvable (Twisted G)` -/

class InvPair (Γ : Type) [Group Γ] where
  a : Γ
  b : Γ
  a_sq : a * a = 1
  b_sq : b * b = 1
  ab_comm : a * b = b * a

instance : InvPair G where
  a := G.a
  b := G.b
  a_sq := G.a_sq
  b_sq := G.b_sq
  ab_comm := G.a_comm_b

instance : InvPair G.F1 where
  a := G.aF1
  b := G.bF1
  a_sq := Subtype.ext G.a_sq
  b_sq := Subtype.ext G.b_sq
  ab_comm := Subtype.ext G.a_comm_b

/-- The twisted group algebra `(ℂΓ)^J` for a commuting pair of involutions `a, b ∈ Γ`. -/
def Twisted (Γ : Type) [Group Γ] [InvPair Γ] : Type :=
  MonoidAlgebra ℂ Γ

namespace Twisted

variable {Γ : Type} [Group Γ] [InvPair Γ]

noncomputable instance : Ring (Twisted Γ) := inferInstanceAs (Ring (MonoidAlgebra ℂ Γ))
noncomputable instance : Algebra ℂ (Twisted Γ) := inferInstanceAs (Algebra ℂ (MonoidAlgebra ℂ Γ))
instance [Finite Γ] : Module.Finite ℂ (Twisted Γ) :=
  inferInstanceAs (Module.Finite ℂ (MonoidAlgebra ℂ Γ))
instance [Finite Γ] : IsSemisimpleRing (Twisted Γ) :=
  inferInstanceAs (IsSemisimpleRing (MonoidAlgebra ℂ Γ))

noncomputable def toMA : Twisted Γ ≃ₐ[ℂ] MonoidAlgebra ℂ Γ := AlgEquiv.refl
noncomputable def ofMA : MonoidAlgebra ℂ Γ ≃ₐ[ℂ] Twisted Γ := AlgEquiv.refl

noncomputable def tSingle (g : Γ) (c : ℂ) : Twisted Γ :=
  ofMA (MonoidAlgebra.single g c)

noncomputable def tCoeff (x : Twisted Γ) : Γ →₀ ℂ :=
  (toMA x).coeff

noncomputable def coeffLin : Twisted Γ →ₗ[ℂ] (Γ →₀ ℂ) where
  toFun := tCoeff
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def liftLin {M : Type*} [AddCommMonoid M] [Module ℂ M] (f : Γ → M) :
    Twisted Γ →ₗ[ℂ] M :=
  (Finsupp.lsum ℂ (fun g => LinearMap.toSpanSingleton ℂ M (f g))).comp coeffLin

lemma liftLin_tSingle {M : Type*} [AddCommMonoid M] [Module ℂ M] (f : Γ → M) (g : Γ) (c : ℂ) :
    liftLin f (tSingle g c) = c • f g := by
  change (Finsupp.lsum ℂ (fun g => LinearMap.toSpanSingleton ℂ M (f g)))
    (Finsupp.single g c) = c • f g
  simp [Finsupp.lsum_single]

lemma tSingle_one_eq_one : (tSingle (Γ := Γ) 1 1) = 1 := rfl

lemma tSingle_mul (g₁ g₂ : Γ) (c₁ c₂ : ℂ) :
    tSingle g₁ c₁ * tSingle g₂ c₂ = tSingle (g₁ * g₂) (c₁ * c₂) := by
  change ofMA (MonoidAlgebra.single g₁ c₁ * MonoidAlgebra.single g₂ c₂) =
    ofMA (MonoidAlgebra.single (g₁ * g₂) (c₁ * c₂))
  rw [MonoidAlgebra.single_mul_single]

lemma tSingle_mul_one (g₁ g₂ : Γ) :
    tSingle g₁ (1 : ℂ) * tSingle g₂ 1 = tSingle (g₁ * g₂) 1 := by
  rw [tSingle_mul, mul_one]

lemma smul_tSingle (c d : ℂ) (g : Γ) : c • tSingle g d = tSingle g (c * d) := by
  change ofMA (c • MonoidAlgebra.single g d) = ofMA (MonoidAlgebra.single g (c * d))
  rw [MonoidAlgebra.smul_single, smul_eq_mul]

lemma induction_linear {motive : Twisted Γ → Prop} (x : Twisted Γ)
    (h0 : motive 0) (hadd : ∀ u v, motive u → motive v → motive (u + v))
    (hsingle : ∀ g c, motive (tSingle g c)) : motive x :=
  MonoidAlgebra.induction_linear (motive := fun y => motive (ofMA y)) (toMA x) h0 hadd hsingle

lemma linearMap_ext {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f₁ f₂ : Twisted Γ →ₗ[ℂ] M} (h : ∀ g : Γ, f₁ (tSingle g 1) = f₂ (tSingle g 1)) :
    f₁ = f₂ := by
  ext x
  refine induction_linear (motive := fun z => f₁ z = f₂ z) x (by rw [map_zero, map_zero])
    (fun u v hu hv => by rw [map_add, map_add, hu, hv]) (fun g c => ?_)
  have hc : tSingle g c = c • tSingle g 1 := by rw [smul_tSingle, mul_one]
  rw [hc, map_smul, map_smul, h g]

lemma sum_tSingle (x : Twisted Γ) :
    ∑ g ∈ (tCoeff x).support, tSingle g (tCoeff x g) = x :=
  MonoidAlgebra.sum_coeff_single (toMA x)

noncomputable def ePlus : Twisted Γ :=
  (1 / 2 : ℂ) • (1 + tSingle (InvPair.a : Γ) 1)

noncomputable def eMinus : Twisted Γ :=
  (1 / 2 : ℂ) • (1 - tSingle (InvPair.a : Γ) 1)

noncomputable def tB : Twisted Γ :=
  tSingle (InvPair.b : Γ) 1

noncomputable def tA : Twisted Γ :=
  tSingle (InvPair.a : Γ) 1

lemma tA_sq : (tA (Γ := Γ)) * tA = 1 := by
  rw [tA, tSingle_mul_one, InvPair.a_sq, tSingle_one_eq_one]

lemma tB_sq : (tB (Γ := Γ)) * tB = 1 := by
  rw [tB, tSingle_mul_one, InvPair.b_sq, tSingle_one_eq_one]

lemma tA_comm_tB : (tA (Γ := Γ)) * tB = tB * tA := by
  rw [tA, tB, tSingle_mul_one, tSingle_mul_one, InvPair.ab_comm]

lemma ePlus_add_eMinus : (ePlus (Γ := Γ)) + eMinus = 1 := by
  simp only [ePlus, eMinus, ← smul_add, add_add_sub_cancel, ← two_smul ℂ (1 : Twisted Γ),
    smul_smul]
  norm_num

lemma ePlus_sq : (ePlus (Γ := Γ)) * ePlus = ePlus := by
  simp only [ePlus, smul_mul_smul_comm]
  have h : (1 + tA (Γ := Γ)) * (1 + tA) = (2 : ℂ) • (1 + tA) := by
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, tA_sq, two_smul]
    abel
  change ((1 / 2 : ℂ) * (1 / 2)) • ((1 + tA) * (1 + tA)) = (1 / 2 : ℂ) • (1 + tA)
  rw [h, smul_smul]; norm_num

lemma eMinus_sq : (eMinus (Γ := Γ)) * eMinus = eMinus := by
  simp only [eMinus, smul_mul_smul_comm]
  have h : (1 - tA (Γ := Γ)) * (1 - tA) = (2 : ℂ) • (1 - tA) := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, tA_sq, two_smul]
    abel
  change ((1 / 2 : ℂ) * (1 / 2)) • ((1 - tA) * (1 - tA)) = (1 / 2 : ℂ) • (1 - tA)
  rw [h, smul_smul]; norm_num

lemma ePlus_mul_eMinus : (ePlus (Γ := Γ)) * eMinus = 0 := by
  simp only [ePlus, eMinus, smul_mul_smul_comm]
  have h : (1 + tA (Γ := Γ)) * (1 - tA) = 0 := by
    rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, tA_sq]; abel
  change ((1 / 2 : ℂ) * (1 / 2)) • ((1 + tA) * (1 - tA)) = 0
  rw [h, smul_zero]

lemma eMinus_mul_ePlus : (eMinus (Γ := Γ)) * ePlus = 0 := by
  simp only [ePlus, eMinus, smul_mul_smul_comm]
  have h : (1 - tA (Γ := Γ)) * (1 + tA) = 0 := by
    rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, tA_sq]; abel
  change ((1 / 2 : ℂ) * (1 / 2)) • ((1 - tA) * (1 + tA)) = 0
  rw [h, smul_zero]

lemma ePlus_comm_tB : (ePlus (Γ := Γ)) * tB = tB * ePlus := by
  simp only [ePlus, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one]
  change (1 / 2 : ℂ) • (tB + tA * tB) = (1 / 2 : ℂ) • (tB + tB * tA)
  rw [tA_comm_tB]

lemma eMinus_comm_tB : (eMinus (Γ := Γ)) * tB = tB * eMinus := by
  simp only [eMinus, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one]
  change (1 / 2 : ℂ) • (tB - tA * tB) = (1 / 2 : ℂ) • (tB - tB * tA)
  rw [tA_comm_tB]

noncomputable def tU : Twisted Γ :=
  ePlus + eMinus * tB

lemma tU_mul_ePlus : (tU (Γ := Γ)) * ePlus = ePlus := by
  rw [tU, add_mul, ePlus_sq, mul_assoc, ← ePlus_comm_tB, ← mul_assoc, eMinus_mul_ePlus, zero_mul,
    add_zero]

lemma ePlus_mul_tU : (ePlus (Γ := Γ)) * tU = ePlus := by
  rw [tU, mul_add, ePlus_sq, ← mul_assoc, ePlus_mul_eMinus, zero_mul, add_zero]

lemma tU_mul_eMinus : (tU (Γ := Γ)) * eMinus = eMinus * tB := by
  rw [tU, add_mul, ePlus_mul_eMinus, zero_add, mul_assoc, ← eMinus_comm_tB, ← mul_assoc, eMinus_sq]

lemma eMinus_mul_tU : (eMinus (Γ := Γ)) * tU = eMinus * tB := by
  rw [tU, mul_add, eMinus_mul_ePlus, zero_add, ← mul_assoc, eMinus_sq]

lemma tU_sq : (tU (Γ := Γ)) * tU = 1 := by
  calc (tU (Γ := Γ)) * tU
      = (ePlus + eMinus * tB) * tU := rfl
    _ = ePlus * tU + eMinus * tB * tU := add_mul _ _ _
    _ = ePlus + tB * (eMinus * tU) := by rw [ePlus_mul_tU, eMinus_comm_tB, mul_assoc]
    _ = ePlus + tB * (eMinus * tB) := by rw [eMinus_mul_tU]
    _ = ePlus + eMinus * (tB * tB) := by rw [← mul_assoc, ← eMinus_comm_tB, mul_assoc]
    _ = ePlus + eMinus := by rw [tB_sq, mul_one]
    _ = 1 := ePlus_add_eMinus

noncomputable def tJ : Twisted Γ ⊗[ℂ] Twisted Γ :=
  ePlus ⊗ₜ[ℂ] 1 + eMinus ⊗ₜ[ℂ] tB

lemma tJ_sq : (tJ (Γ := Γ)) * tJ = 1 := by
  rw [tJ, add_mul, mul_add, mul_add]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, ePlus_sq, eMinus_sq, ePlus_mul_eMinus,
    eMinus_mul_ePlus, tB_sq, one_mul, mul_one, TensorProduct.zero_tmul, add_zero, zero_add]
  rw [← TensorProduct.add_tmul, ePlus_add_eMinus]
  rfl

noncomputable def tComul : Twisted Γ →ₗ[ℂ] Twisted Γ ⊗[ℂ] Twisted Γ :=
  liftLin (fun g : Γ => tJ * (tSingle g 1 ⊗ₜ[ℂ] tSingle g 1) * tJ)

noncomputable def tCounit : Twisted Γ →ₗ[ℂ] ℂ :=
  liftLin (fun _ : Γ => (1 : ℂ))

noncomputable def tAntipode : Twisted Γ →ₗ[ℂ] Twisted Γ :=
  liftLin (fun g : Γ => tU * tSingle g⁻¹ 1 * tU)

lemma tComul_single (g : Γ) :
    tComul (tSingle g 1) = tJ * (tSingle g 1 ⊗ₜ[ℂ] tSingle g 1) * tJ := by
  rw [tComul, liftLin_tSingle, one_smul]

lemma tCounit_single (g : Γ) (c : ℂ) : tCounit (tSingle g c) = c := by
  rw [tCounit, liftLin_tSingle, smul_eq_mul, mul_one]

lemma tAntipode_single (g : Γ) :
    tAntipode (tSingle g 1) = tU * tSingle g⁻¹ 1 * tU := by
  rw [tAntipode, liftLin_tSingle, one_smul]

lemma tComul_single_expand (g : Γ) :
    tComul (tSingle g 1) =
      (ePlus * tSingle g 1 * ePlus) ⊗ₜ[ℂ] tSingle g 1 +
      (ePlus * tSingle g 1 * eMinus) ⊗ₜ[ℂ] (tSingle g 1 * tB) +
      (eMinus * tSingle g 1 * ePlus) ⊗ₜ[ℂ] (tB * tSingle g 1) +
      (eMinus * tSingle g 1 * eMinus) ⊗ₜ[ℂ] (tB * tSingle g 1 * tB) := by
  rw [tComul_single, tJ]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  abel

lemma tCounit_one : tCounit (1 : Twisted Γ) = 1 := by
  rw [← tSingle_one_eq_one, tCounit_single]

lemma tCounit_ePlus : tCounit (ePlus (Γ := Γ)) = 1 := by
  rw [ePlus, map_smul, map_add, tCounit_one, tCounit_single]
  norm_num

lemma tCounit_eMinus : tCounit (eMinus (Γ := Γ)) = 0 := by
  rw [eMinus, map_smul, map_sub, tCounit_one, tCounit_single]
  norm_num

lemma tCounit_mul (x y : Twisted Γ) : tCounit (x * y) = tCounit x * tCounit y := by
  have heq : (LinearMap.mul ℂ (Twisted Γ)).compr₂ tCounit =
      (LinearMap.mul ℂ ℂ).compl₁₂ tCounit tCounit := by
    apply linearMap_ext; intro g₁
    apply linearMap_ext; intro g₂
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      tSingle_mul_one, tCounit_single, mul_one]
  have := LinearMap.congr_fun (LinearMap.congr_fun heq x) y
  simpa only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply'] using this

lemma tComul_one : tComul (1 : Twisted Γ) = 1 := by
  rw [← tSingle_one_eq_one, tComul_single]
  have h1 : (tSingle (Γ := Γ) 1 1 ⊗ₜ[ℂ] tSingle (Γ := Γ) 1 1) = 1 := rfl
  rw [h1, mul_one, tJ_sq]

lemma tComul_mul (x y : Twisted Γ) : tComul (x * y) = tComul x * tComul y := by
  have heq : (LinearMap.mul ℂ (Twisted Γ)).compr₂ tComul =
      (LinearMap.mul ℂ (Twisted Γ ⊗[ℂ] Twisted Γ)).compl₁₂ tComul tComul := by
    apply linearMap_ext; intro g₁
    apply linearMap_ext; intro g₂
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
    rw [tSingle_mul_one, tComul_single, tComul_single, tComul_single]
    calc tJ * (tSingle (g₁ * g₂) 1 ⊗ₜ[ℂ] tSingle (g₁ * g₂) 1) * tJ
        = tJ * ((tSingle g₁ 1 ⊗ₜ[ℂ] tSingle g₁ 1) * (1 : Twisted Γ ⊗[ℂ] Twisted Γ) *
            (tSingle g₂ 1 ⊗ₜ[ℂ] tSingle g₂ 1)) * tJ := by
          rw [mul_one, Algebra.TensorProduct.tmul_mul_tmul, tSingle_mul_one]
      _ = tJ * ((tSingle g₁ 1 ⊗ₜ[ℂ] tSingle g₁ 1) * (tJ * tJ) *
            (tSingle g₂ 1 ⊗ₜ[ℂ] tSingle g₂ 1)) * tJ := by rw [tJ_sq]
      _ = (tJ * (tSingle g₁ 1 ⊗ₜ[ℂ] tSingle g₁ 1) * tJ) *
            (tJ * (tSingle g₂ 1 ⊗ₜ[ℂ] tSingle g₂ 1) * tJ) := by simp only [mul_assoc]
  have := LinearMap.congr_fun (LinearMap.congr_fun heq x) y
  simpa only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply'] using this

lemma tAntipode_mul (x y : Twisted Γ) : tAntipode (x * y) = tAntipode y * tAntipode x := by
  have heq : (LinearMap.mul ℂ (Twisted Γ)).compr₂ tAntipode =
      ((LinearMap.mul ℂ (Twisted Γ)).flip).compl₁₂ tAntipode tAntipode := by
    apply linearMap_ext; intro g₁
    apply linearMap_ext; intro g₂
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
      LinearMap.mul_apply']
    rw [tSingle_mul_one, tAntipode_single, tAntipode_single, tAntipode_single, mul_inv_rev]
    calc tU * tSingle (g₂⁻¹ * g₁⁻¹) 1 * tU
        = tU * (tSingle g₂⁻¹ 1 * (1 : Twisted Γ) * tSingle g₁⁻¹ 1) * tU := by
          rw [mul_one, tSingle_mul_one]
      _ = tU * (tSingle g₂⁻¹ 1 * (tU * tU) * tSingle g₁⁻¹ 1) * tU := by rw [tU_sq]
      _ = (tU * tSingle g₂⁻¹ 1 * tU) * (tU * tSingle g₁⁻¹ 1 * tU) := by simp only [mul_assoc]
  have := LinearMap.congr_fun (LinearMap.congr_fun heq x) y
  simpa only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
    LinearMap.mul_apply'] using this

lemma tAntipode_one : tAntipode (1 : Twisted Γ) = 1 := by
  rw [← tSingle_one_eq_one, tAntipode_single, inv_one, tSingle_one_eq_one, mul_one, tU_sq]

lemma tAntipode_tA : tAntipode (tA (Γ := Γ)) = tA := by
  rw [tA, tAntipode_single]
  have hai : (InvPair.a : Γ)⁻¹ = InvPair.a := inv_eq_of_mul_eq_one_right InvPair.a_sq
  rw [hai]
  have hcomm : tU * tA (Γ := Γ) = tA * tU := by
    rw [tU, add_mul, mul_add]
    have ha1 : ePlus * tA (Γ := Γ) = tA * ePlus := by
      simp only [ePlus, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one]; rfl
    have ha2 : eMinus * tA (Γ := Γ) = tA * eMinus := by
      simp only [eMinus, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one]; rfl
    rw [ha1, mul_assoc, ← tA_comm_tB, ← mul_assoc, ha2, mul_assoc]
  change tU * tA * tU = tA
  rw [hcomm, mul_assoc, tU_sq, mul_one]

lemma tAntipode_tB : tAntipode (tB (Γ := Γ)) = tB := by
  rw [tB, tAntipode_single]
  have hbi : (InvPair.b : Γ)⁻¹ = InvPair.b := inv_eq_of_mul_eq_one_right InvPair.b_sq
  rw [hbi]
  have hcomm : tU * tB (Γ := Γ) = tB * tU := by
    rw [tU, add_mul, mul_add, ePlus_comm_tB, mul_assoc, ← mul_assoc eMinus, eMinus_comm_tB,
      mul_assoc, ← eMinus_comm_tB]
  change tU * tB * tU = tB
  rw [hcomm, mul_assoc, tU_sq, mul_one]

lemma tAntipode_ePlus : tAntipode (ePlus (Γ := Γ)) = ePlus := by
  rw [ePlus, map_smul, map_add]
  change (1 / 2 : ℂ) • (tAntipode 1 + tAntipode tA) = (1 / 2 : ℂ) • (1 + tA)
  rw [tAntipode_one, tAntipode_tA]

lemma tAntipode_eMinus : tAntipode (eMinus (Γ := Γ)) = eMinus := by
  have := congrArg tAntipode (ePlus_add_eMinus (Γ := Γ))
  rw [map_add, tAntipode_ePlus, tAntipode_one] at this
  exact add_left_cancel (this.trans (ePlus_add_eMinus (Γ := Γ)).symm)

lemma tComul_tA : tComul (tA (Γ := Γ)) = tA ⊗ₜ[ℂ] tA := by
  rw [tA, tComul_single]
  have hcomm : (tA (Γ := Γ) ⊗ₜ[ℂ] tA) * tJ = tJ * (tA ⊗ₜ[ℂ] tA) := by
    rw [tJ, mul_add, add_mul]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, tA_comm_tB]
    have hae1 : (tA (Γ := Γ)) * ePlus = ePlus * tA := by
      simp only [ePlus, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul]; rfl
    have hae2 : (tA (Γ := Γ)) * eMinus = eMinus * tA := by
      simp only [eMinus, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul]; rfl
    rw [hae1, hae2]
  change tJ * (tA ⊗ₜ[ℂ] tA) * tJ = tA ⊗ₜ[ℂ] tA
  rw [mul_assoc, hcomm, ← mul_assoc, tJ_sq, one_mul]

lemma tComul_tB : tComul (tB (Γ := Γ)) = tB ⊗ₜ[ℂ] tB := by
  rw [tB, tComul_single]
  have hcomm : (tB (Γ := Γ) ⊗ₜ[ℂ] tB) * tJ = tJ * (tB ⊗ₜ[ℂ] tB) := by
    rw [tJ, mul_add, add_mul]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ePlus_comm_tB, eMinus_comm_tB]
  change tJ * (tB ⊗ₜ[ℂ] tB) * tJ = tB ⊗ₜ[ℂ] tB
  rw [mul_assoc, hcomm, ← mul_assoc, tJ_sq, one_mul]

lemma tComul_ePlus : tComul (ePlus (Γ := Γ)) = ePlus ⊗ₜ[ℂ] ePlus + eMinus ⊗ₜ[ℂ] eMinus := by
  have h1 : tComul (ePlus (Γ := Γ)) =
      (1 / 2 : ℂ) • (1 ⊗ₜ[ℂ] 1 + tSingle (InvPair.a : Γ) 1 ⊗ₜ[ℂ] tSingle (InvPair.a : Γ) 1) := by
    rw [ePlus, map_smul, map_add, tComul_one]
    change (1 / 2 : ℂ) • (1 ⊗ₜ[ℂ] 1 + tComul tA) = _
    rw [tComul_tA]; rfl
  rw [h1]
  simp only [ePlus, eMinus, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, smul_add, smul_sub, smul_smul]
  have hhalf : ((1 / 2 : ℂ) * (1 / 2)) = (1 / 4 : ℂ) := by norm_num
  rw [hhalf]
  have h4 : ∀ u : Twisted Γ ⊗[ℂ] Twisted Γ,
      (1 / 4 : ℂ) • u + (1 / 4 : ℂ) • u = (1 / 2 : ℂ) • u :=
    fun u => by rw [← add_smul]; norm_num
  calc (1 / 2 : ℂ) • ((1 : Twisted Γ) ⊗ₜ[ℂ] 1) +
        (1 / 2 : ℂ) • (tSingle (InvPair.a : Γ) 1 ⊗ₜ[ℂ] tSingle (InvPair.a : Γ) 1)
      = ((1 / 4 : ℂ) • ((1 : Twisted Γ) ⊗ₜ[ℂ] 1) + (1 / 4 : ℂ) • ((1 : Twisted Γ) ⊗ₜ[ℂ] 1)) +
        ((1 / 4 : ℂ) • (tSingle (InvPair.a : Γ) 1 ⊗ₜ[ℂ] tSingle (InvPair.a : Γ) 1) +
         (1 / 4 : ℂ) • (tSingle (InvPair.a : Γ) 1 ⊗ₜ[ℂ] tSingle (InvPair.a : Γ) 1)) := by
        rw [h4, h4]
    _ = _ := by abel

lemma tComul_eMinus : tComul (eMinus (Γ := Γ)) = ePlus ⊗ₜ[ℂ] eMinus + eMinus ⊗ₜ[ℂ] ePlus := by
  have h1 : tComul (eMinus (Γ := Γ)) =
      (1 / 2 : ℂ) • (1 ⊗ₜ[ℂ] 1 - tSingle (InvPair.a : Γ) 1 ⊗ₜ[ℂ] tSingle (InvPair.a : Γ) 1) := by
    rw [eMinus, map_smul, map_sub, tComul_one]
    change (1 / 2 : ℂ) • (1 ⊗ₜ[ℂ] 1 - tComul tA) = _
    rw [tComul_tA]; rfl
  rw [h1]
  simp only [ePlus, eMinus, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, smul_add, smul_sub, smul_smul]
  have hhalf : ((1 / 2 : ℂ) * (1 / 2)) = (1 / 4 : ℂ) := by norm_num
  rw [hhalf]
  have h4 : ∀ u : Twisted Γ ⊗[ℂ] Twisted Γ,
      (1 / 4 : ℂ) • u + (1 / 4 : ℂ) • u = (1 / 2 : ℂ) • u :=
    fun u => by rw [← add_smul]; norm_num
  calc (1 / 2 : ℂ) • ((1 : Twisted Γ) ⊗ₜ[ℂ] 1) -
        (1 / 2 : ℂ) • (tSingle (InvPair.a : Γ) 1 ⊗ₜ[ℂ] tSingle (InvPair.a : Γ) 1)
      = ((1 / 4 : ℂ) • ((1 : Twisted Γ) ⊗ₜ[ℂ] 1) + (1 / 4 : ℂ) • ((1 : Twisted Γ) ⊗ₜ[ℂ] 1)) -
        ((1 / 4 : ℂ) • (tSingle (InvPair.a : Γ) 1 ⊗ₜ[ℂ] tSingle (InvPair.a : Γ) 1) +
         (1 / 4 : ℂ) • (tSingle (InvPair.a : Γ) 1 ⊗ₜ[ℂ] tSingle (InvPair.a : Γ) 1)) := by
        rw [h4, h4]
    _ = _ := by abel

lemma tComul_coassoc :
    (TensorProduct.assoc ℂ (Twisted Γ) (Twisted Γ) (Twisted Γ)).toLinearMap ∘ₗ
      LinearMap.rTensor (Twisted Γ) tComul ∘ₗ tComul =
    LinearMap.lTensor (Twisted Γ) tComul ∘ₗ tComul := by
  let tComulAlg : Twisted Γ →ₐ[ℂ] Twisted Γ ⊗[ℂ] Twisted Γ :=
    AlgHom.ofLinearMap tComul tComul_one tComul_mul
  let rAlg : (Twisted Γ ⊗[ℂ] Twisted Γ) →ₐ[ℂ] (Twisted Γ ⊗[ℂ] Twisted Γ) ⊗[ℂ] Twisted Γ :=
    Algebra.TensorProduct.map tComulAlg (AlgHom.id ℂ (Twisted Γ))
  let lAlg : (Twisted Γ ⊗[ℂ] Twisted Γ) →ₐ[ℂ] Twisted Γ ⊗[ℂ] (Twisted Γ ⊗[ℂ] Twisted Γ) :=
    Algebra.TensorProduct.map (AlgHom.id ℂ (Twisted Γ)) tComulAlg
  let assAlg : (Twisted Γ ⊗[ℂ] Twisted Γ) ⊗[ℂ] Twisted Γ ≃ₐ[ℂ]
      Twisted Γ ⊗[ℂ] (Twisted Γ ⊗[ℂ] Twisted Γ) :=
    Algebra.TensorProduct.assoc ℂ ℂ ℂ (Twisted Γ) (Twisted Γ) (Twisted Γ)
  have hLHS : ∀ x : Twisted Γ ⊗[ℂ] Twisted Γ,
      (TensorProduct.assoc ℂ (Twisted Γ) (Twisted Γ) (Twisted Γ)).toLinearMap
        (LinearMap.rTensor (Twisted Γ) tComul x) = assAlg (rAlg x) := by
    intro x
    refine TensorProduct.induction_on x (by simp) (fun a b => rfl) (fun u v hu hv => by
      simp [map_add, hu, hv])
  have hRHS : ∀ x : Twisted Γ ⊗[ℂ] Twisted Γ,
      LinearMap.lTensor (Twisted Γ) tComul x = lAlg x := by
    intro x
    refine TensorProduct.induction_on x (by simp) (fun a b => rfl) (fun u v hu hv => by
      simp [map_add, hu, hv])
  have hrJ : assAlg (rAlg tJ) =
      ePlus ⊗ₜ[ℂ] (ePlus ⊗ₜ[ℂ] 1) + eMinus ⊗ₜ[ℂ] (eMinus ⊗ₜ[ℂ] 1) +
      ePlus ⊗ₜ[ℂ] (eMinus ⊗ₜ[ℂ] tB) + eMinus ⊗ₜ[ℂ] (ePlus ⊗ₜ[ℂ] tB) := by
    rw [tJ, map_add, map_add]
    change assAlg (tComul ePlus ⊗ₜ[ℂ] 1) + assAlg (tComul eMinus ⊗ₜ[ℂ] tB) = _
    rw [tComul_ePlus, tComul_eMinus, TensorProduct.add_tmul, TensorProduct.add_tmul,
      map_add, map_add]
    change (ePlus ⊗ₜ[ℂ] (ePlus ⊗ₜ[ℂ] 1) + eMinus ⊗ₜ[ℂ] (eMinus ⊗ₜ[ℂ] 1)) +
      (ePlus ⊗ₜ[ℂ] (eMinus ⊗ₜ[ℂ] tB) + eMinus ⊗ₜ[ℂ] (ePlus ⊗ₜ[ℂ] tB)) = _
    abel
  have haJ1 : assAlg (tJ ⊗ₜ[ℂ] (1 : Twisted Γ)) =
      ePlus ⊗ₜ[ℂ] (1 ⊗ₜ[ℂ] 1) + eMinus ⊗ₜ[ℂ] (tB ⊗ₜ[ℂ] 1) := by
    rw [tJ, TensorProduct.add_tmul, map_add]; rfl
  have hlJ : lAlg tJ =
      ePlus ⊗ₜ[ℂ] (1 ⊗ₜ[ℂ] 1) + eMinus ⊗ₜ[ℂ] (tB ⊗ₜ[ℂ] tB) := by
    rw [tJ, map_add]
    change ePlus ⊗ₜ[ℂ] tComul 1 + eMinus ⊗ₜ[ℂ] tComul tB = _
    rw [tComul_one, tComul_tB]; rfl
  have h1J : (1 : Twisted Γ) ⊗ₜ[ℂ] (tJ (Γ := Γ)) =
      1 ⊗ₜ[ℂ] (ePlus ⊗ₜ[ℂ] 1) + 1 ⊗ₜ[ℂ] (eMinus ⊗ₜ[ℂ] tB) := by
    rw [tJ, TensorProduct.tmul_add]
  have hCocyc : assAlg (rAlg tJ) * assAlg (tJ ⊗ₜ[ℂ] (1 : Twisted Γ)) = lAlg tJ * (1 ⊗ₜ[ℂ] tJ) := by
    rw [hrJ, haJ1, hlJ, h1J]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      ePlus_sq, eMinus_sq, ePlus_mul_eMinus, eMinus_mul_ePlus, tB_sq,
      one_mul, mul_one, TensorProduct.zero_tmul, add_zero, zero_add,
      ePlus_comm_tB, eMinus_comm_tB]
    abel
  have hCocyc' : assAlg (tJ ⊗ₜ[ℂ] (1 : Twisted Γ)) * assAlg (rAlg tJ) = (1 ⊗ₜ[ℂ] tJ) * lAlg tJ := by
    rw [hrJ, haJ1, hlJ, h1J]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      ePlus_sq, eMinus_sq, ePlus_mul_eMinus, eMinus_mul_ePlus, tB_sq,
      one_mul, mul_one, TensorProduct.zero_tmul, add_zero, zero_add,
      ePlus_comm_tB, eMinus_comm_tB]
    abel
  apply linearMap_ext; intro g
  simp only [LinearMap.comp_apply]
  rw [hLHS, hRHS, tComul_single, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
  have hrg : assAlg (rAlg (tSingle g 1 ⊗ₜ[ℂ] tSingle g 1)) =
      assAlg (tJ ⊗ₜ[ℂ] 1) * (tSingle g 1 ⊗ₜ[ℂ] (tSingle g 1 ⊗ₜ[ℂ] tSingle g 1)) *
        assAlg (tJ ⊗ₜ[ℂ] 1) := by
    change assAlg (tComul (tSingle g 1) ⊗ₜ[ℂ] tSingle g 1) = _
    rw [tComul_single]
    have h1 : (tJ * (tSingle g 1 ⊗ₜ[ℂ] tSingle g 1) * tJ) ⊗ₜ[ℂ] tSingle g 1 =
        (tJ ⊗ₜ[ℂ] 1) * ((tSingle g 1 ⊗ₜ[ℂ] tSingle g 1) ⊗ₜ[ℂ] tSingle g 1) * (tJ ⊗ₜ[ℂ] 1) := by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [h1, map_mul, map_mul]; rfl
  have hlg : lAlg (tSingle g 1 ⊗ₜ[ℂ] tSingle g 1) =
      (1 ⊗ₜ[ℂ] tJ) * (tSingle g 1 ⊗ₜ[ℂ] (tSingle g 1 ⊗ₜ[ℂ] tSingle g 1)) * (1 ⊗ₜ[ℂ] tJ) := by
    change tSingle g 1 ⊗ₜ[ℂ] tComul (tSingle g 1) = _
    rw [tComul_single]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [hrg, hlg]
  calc assAlg (rAlg tJ) *
        (assAlg (tJ ⊗ₜ[ℂ] 1) * (tSingle g 1 ⊗ₜ[ℂ] (tSingle g 1 ⊗ₜ[ℂ] tSingle g 1)) *
          assAlg (tJ ⊗ₜ[ℂ] 1)) *
        assAlg (rAlg tJ)
      = (assAlg (rAlg tJ) * assAlg (tJ ⊗ₜ[ℂ] 1)) *
          (tSingle g 1 ⊗ₜ[ℂ] (tSingle g 1 ⊗ₜ[ℂ] tSingle g 1)) *
          (assAlg (tJ ⊗ₜ[ℂ] 1) * assAlg (rAlg tJ)) := by simp only [mul_assoc]
    _ = (lAlg tJ * (1 ⊗ₜ[ℂ] tJ)) *
          (tSingle g 1 ⊗ₜ[ℂ] (tSingle g 1 ⊗ₜ[ℂ] tSingle g 1)) *
          ((1 ⊗ₜ[ℂ] tJ) * lAlg tJ) := by rw [hCocyc, hCocyc']
    _ = lAlg tJ *
        ((1 ⊗ₜ[ℂ] tJ) * (tSingle g 1 ⊗ₜ[ℂ] (tSingle g 1 ⊗ₜ[ℂ] tSingle g 1)) * (1 ⊗ₜ[ℂ] tJ)) *
        lAlg tJ := by simp only [mul_assoc]

lemma tComul_rTensor_counit :
    LinearMap.rTensor (Twisted Γ) tCounit ∘ₗ tComul =
      (TensorProduct.mk ℂ ℂ (Twisted Γ)) 1 := by
  apply linearMap_ext; intro g
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
  rw [tComul_single_expand]
  simp only [map_add, LinearMap.rTensor_tmul, tCounit_mul, tCounit_ePlus, tCounit_eMinus,
    tCounit_single, mul_one, mul_zero, TensorProduct.zero_tmul, add_zero]

lemma tComul_lTensor_counit :
    LinearMap.lTensor (Twisted Γ) tCounit ∘ₗ tComul =
      (TensorProduct.mk ℂ (Twisted Γ) ℂ).flip 1 := by
  apply linearMap_ext; intro g
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  rw [tComul_single_expand]
  simp only [map_add, LinearMap.lTensor_tmul, tCounit_mul, tB, tCounit_single, mul_one]
  rw [← TensorProduct.add_tmul, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul]
  congr 1
  calc ePlus * tSingle g 1 * ePlus + ePlus * tSingle g 1 * eMinus +
        eMinus * tSingle g 1 * ePlus + eMinus * tSingle g 1 * eMinus
      = (ePlus + eMinus) * tSingle g 1 * (ePlus + eMinus) := by
        simp only [add_mul, mul_add]; abel
    _ = tSingle g 1 := by rw [ePlus_add_eMinus, one_mul, mul_one]

lemma tAntipode_rTensor :
    LinearMap.mul' ℂ (Twisted Γ) ∘ₗ LinearMap.rTensor (Twisted Γ) tAntipode ∘ₗ tComul =
      Algebra.linearMap ℂ (Twisted Γ) ∘ₗ tCounit := by
  apply linearMap_ext; intro g
  simp only [LinearMap.comp_apply, tCounit_single, Algebra.linearMap_apply, map_one]
  rw [tComul_single_expand]
  simp only [map_add, LinearMap.rTensor_tmul, LinearMap.mul'_apply, tAntipode_mul,
    tAntipode_ePlus, tAntipode_eMinus, tAntipode_single]
  have hT1 : ePlus * (tU * tSingle g⁻¹ 1 * tU * ePlus) * tSingle g 1 =
      ePlus * tSingle g⁻¹ 1 * ePlus * tSingle g 1 := by
    calc ePlus * (tU * tSingle g⁻¹ 1 * tU * ePlus) * tSingle g 1
        = (ePlus * tU) * tSingle g⁻¹ 1 * (tU * ePlus) * tSingle g 1 := by simp only [mul_assoc]
      _ = ePlus * tSingle g⁻¹ 1 * ePlus * tSingle g 1 := by rw [ePlus_mul_tU, tU_mul_ePlus]
  have hT2 : eMinus * (tU * tSingle g⁻¹ 1 * tU * ePlus) * (tSingle g 1 * tB) =
      eMinus * tB * tSingle g⁻¹ 1 * ePlus * tSingle g 1 * tB := by
    calc eMinus * (tU * tSingle g⁻¹ 1 * tU * ePlus) * (tSingle g 1 * tB)
        = (eMinus * tU) * tSingle g⁻¹ 1 * (tU * ePlus) * tSingle g 1 * tB := by
          simp only [mul_assoc]
      _ = eMinus * tB * tSingle g⁻¹ 1 * ePlus * tSingle g 1 * tB := by
          rw [eMinus_mul_tU, tU_mul_ePlus]
  have hT3 : ePlus * (tU * tSingle g⁻¹ 1 * tU * eMinus) * (tB * tSingle g 1) =
      ePlus * tSingle g⁻¹ 1 * eMinus * tSingle g 1 := by
    calc ePlus * (tU * tSingle g⁻¹ 1 * tU * eMinus) * (tB * tSingle g 1)
        = (ePlus * tU) * tSingle g⁻¹ 1 * (tU * eMinus) * tB * tSingle g 1 := by
          simp only [mul_assoc]
      _ = ePlus * tSingle g⁻¹ 1 * (eMinus * tB) * tB * tSingle g 1 := by
          rw [ePlus_mul_tU, tU_mul_eMinus]
      _ = ePlus * tSingle g⁻¹ 1 * eMinus * (tB * tB) * tSingle g 1 := by simp only [mul_assoc]
      _ = ePlus * tSingle g⁻¹ 1 * eMinus * tSingle g 1 := by rw [tB_sq, mul_one]
  have hT4 : eMinus * (tU * tSingle g⁻¹ 1 * tU * eMinus) * (tB * tSingle g 1 * tB) =
      eMinus * tB * tSingle g⁻¹ 1 * eMinus * tSingle g 1 * tB := by
    calc eMinus * (tU * tSingle g⁻¹ 1 * tU * eMinus) * (tB * tSingle g 1 * tB)
        = (eMinus * tU) * tSingle g⁻¹ 1 * (tU * eMinus) * tB * tSingle g 1 * tB := by
          simp only [mul_assoc]
      _ = (eMinus * tB) * tSingle g⁻¹ 1 * (eMinus * tB) * tB * tSingle g 1 * tB := by
          rw [eMinus_mul_tU, tU_mul_eMinus]
      _ = eMinus * tB * tSingle g⁻¹ 1 * eMinus * (tB * tB) * tSingle g 1 * tB := by
          simp only [mul_assoc]
      _ = eMinus * tB * tSingle g⁻¹ 1 * eMinus * tSingle g 1 * tB := by rw [tB_sq, mul_one]
  rw [hT1, hT2, hT3, hT4]
  calc ePlus * tSingle g⁻¹ 1 * ePlus * tSingle g 1 +
        eMinus * tB * tSingle g⁻¹ 1 * ePlus * tSingle g 1 * tB +
        ePlus * tSingle g⁻¹ 1 * eMinus * tSingle g 1 +
        eMinus * tB * tSingle g⁻¹ 1 * eMinus * tSingle g 1 * tB
      = ePlus * tSingle g⁻¹ 1 * (ePlus + eMinus) * tSingle g 1 +
        eMinus * tB * tSingle g⁻¹ 1 * (ePlus + eMinus) * tSingle g 1 * tB := by
          simp only [mul_add, add_mul]; abel
    _ = ePlus * (tSingle g⁻¹ 1 * tSingle g 1) +
        eMinus * tB * (tSingle g⁻¹ 1 * tSingle g 1) * tB := by
          rw [ePlus_add_eMinus, mul_one, mul_one]; simp only [mul_assoc]
    _ = ePlus + eMinus * (tB * tB) := by
          rw [tSingle_mul_one, inv_mul_cancel, tSingle_one_eq_one, mul_one, mul_one, mul_assoc]
    _ = 1 := by rw [tB_sq, mul_one, ePlus_add_eMinus]

lemma tAntipode_lTensor :
    LinearMap.mul' ℂ (Twisted Γ) ∘ₗ LinearMap.lTensor (Twisted Γ) tAntipode ∘ₗ tComul =
      Algebra.linearMap ℂ (Twisted Γ) ∘ₗ tCounit := by
  apply linearMap_ext; intro g
  simp only [LinearMap.comp_apply, tCounit_single, Algebra.linearMap_apply, map_one]
  rw [tComul_single_expand]
  simp only [map_add, LinearMap.lTensor_tmul, LinearMap.mul'_apply, tAntipode_mul,
    tAntipode_tB, tAntipode_single]
  have hmb : (eMinus (Γ := Γ)) * tB * tU = eMinus := by
    rw [eMinus_comm_tB, mul_assoc, eMinus_mul_tU, ← mul_assoc, ← eMinus_comm_tB, mul_assoc,
      tB_sq, mul_one]
  have hT1 : ePlus * tSingle g 1 * ePlus * (tU * tSingle g⁻¹ 1 * tU) =
      ePlus * tSingle g 1 * ePlus * tSingle g⁻¹ 1 * tU := by
    calc _ = ePlus * tSingle g 1 * (ePlus * tU) * tSingle g⁻¹ 1 * tU := by simp only [mul_assoc]
      _ = _ := by rw [ePlus_mul_tU]
  have hT2 : ePlus * tSingle g 1 * eMinus * (tB * (tU * tSingle g⁻¹ 1 * tU)) =
      ePlus * tSingle g 1 * eMinus * tSingle g⁻¹ 1 * tU := by
    calc _ = ePlus * tSingle g 1 * (eMinus * tB * tU) * tSingle g⁻¹ 1 * tU := by
          simp only [mul_assoc]
      _ = _ := by rw [hmb]
  have hT3 : eMinus * tSingle g 1 * ePlus * (tU * tSingle g⁻¹ 1 * tU * tB) =
      eMinus * tSingle g 1 * ePlus * tSingle g⁻¹ 1 * tU * tB := by
    calc _ = eMinus * tSingle g 1 * (ePlus * tU) * tSingle g⁻¹ 1 * tU * tB := by
          simp only [mul_assoc]
      _ = _ := by rw [ePlus_mul_tU]
  have hT4 : eMinus * tSingle g 1 * eMinus * (tB * (tU * tSingle g⁻¹ 1 * tU * tB)) =
      eMinus * tSingle g 1 * eMinus * tSingle g⁻¹ 1 * tU * tB := by
    calc _ = eMinus * tSingle g 1 * (eMinus * tB * tU) * tSingle g⁻¹ 1 * tU * tB := by
          simp only [mul_assoc]
      _ = _ := by rw [hmb]
  rw [hT1, hT2, hT3, hT4]
  calc ePlus * tSingle g 1 * ePlus * tSingle g⁻¹ 1 * tU +
        ePlus * tSingle g 1 * eMinus * tSingle g⁻¹ 1 * tU +
        eMinus * tSingle g 1 * ePlus * tSingle g⁻¹ 1 * tU * tB +
        eMinus * tSingle g 1 * eMinus * tSingle g⁻¹ 1 * tU * tB
      = ePlus * tSingle g 1 * (ePlus + eMinus) * tSingle g⁻¹ 1 * tU +
        eMinus * tSingle g 1 * (ePlus + eMinus) * tSingle g⁻¹ 1 * tU * tB := by
          simp only [mul_add, add_mul]; abel
    _ = ePlus * (tSingle g 1 * tSingle g⁻¹ 1) * tU +
        eMinus * (tSingle g 1 * tSingle g⁻¹ 1) * tU * tB := by
          rw [ePlus_add_eMinus, mul_one, mul_one]; simp only [mul_assoc]
    _ = ePlus * tU + (eMinus * tU) * tB := by
          rw [tSingle_mul_one, mul_inv_cancel, tSingle_one_eq_one, mul_one, mul_one]
    _ = 1 := by rw [ePlus_mul_tU, eMinus_mul_tU, mul_assoc, tB_sq, mul_one, ePlus_add_eMinus]

noncomputable instance : HopfAlgebra ℂ (Twisted Γ) where
  comul := tComul
  counit := tCounit
  antipode := tAntipode
  coassoc := tComul_coassoc
  rTensor_counit_comp_comul := tComul_rTensor_counit
  lTensor_counit_comp_comul := tComul_lTensor_counit
  counit_one := tCounit_one
  mul_compr₂_counit := by
    apply linearMap_ext; intro g₁
    apply linearMap_ext; intro g₂
    exact tCounit_mul _ _
  comul_one := tComul_one
  mul_compr₂_comul := by
    apply linearMap_ext; intro g₁
    apply linearMap_ext; intro g₂
    exact tComul_mul _ _
  mul_antipode_rTensor_comul := tAntipode_rTensor
  mul_antipode_lTensor_comul := tAntipode_lTensor

end Twisted

/-! ### Part 2b: Commutative Hopf subalgebra `TwistedN` and `IsLowerSemisolvable (Twisted G)` -/

def bConjN : G.NSub →* G.NSub where
  toFun n := ⟨G.bF1 * n.1 * G.bF1⁻¹, G.instNormalNSub.conj_mem n.1 n.2 G.bF1⟩
  map_one' := by apply Subtype.ext; change G.bF1 * 1 * G.bF1⁻¹ = 1; group
  map_mul' x y := by
    apply Subtype.ext
    change G.bF1 * (x.1 * y.1) * G.bF1⁻¹ = (G.bF1 * x.1 * G.bF1⁻¹) * (G.bF1 * y.1 * G.bF1⁻¹)
    group

lemma bConjN_involution (n : G.NSub) : bConjN (bConjN n) = n := by
  apply Subtype.ext
  change G.bF1 * (G.bF1 * n.1 * G.bF1⁻¹) * G.bF1⁻¹ = n.1
  have hb2 : G.bF1 * G.bF1 = 1 := Subtype.ext G.b_sq
  have hbi : G.bF1⁻¹ = G.bF1 := inv_eq_of_mul_eq_one_right hb2
  rw [hbi]
  calc G.bF1 * (G.bF1 * n.1 * G.bF1) * G.bF1
      = (G.bF1 * G.bF1) * n.1 * (G.bF1 * G.bF1) := by group
    _ = n.1 := by rw [hb2, one_mul, mul_one]

def aN : G.NSub := ⟨G.aF1, G.aF1_mem_NSub⟩

lemma bConjN_aN : bConjN aN = aN := by
  apply Subtype.ext
  change G.bF1 * G.aF1 * G.bF1⁻¹ = G.aF1
  have hcomm : G.bF1 * G.aF1 = G.aF1 * G.bF1 := Subtype.ext G.a_comm_b.symm
  rw [hcomm, mul_inv_cancel_right]

lemma aN_sq : aN * aN = 1 := Subtype.ext (Subtype.ext G.a_sq)

def TwistedN : Type := MonoidAlgebra ℂ G.NSub

namespace TwistedN

noncomputable instance : Ring TwistedN := inferInstanceAs (Ring (MonoidAlgebra ℂ G.NSub))
noncomputable instance : Algebra ℂ TwistedN := inferInstanceAs (Algebra ℂ (MonoidAlgebra ℂ G.NSub))

noncomputable def toMA : TwistedN ≃ₐ[ℂ] MonoidAlgebra ℂ G.NSub := AlgEquiv.refl
noncomputable def ofMA : MonoidAlgebra ℂ G.NSub ≃ₐ[ℂ] TwistedN := AlgEquiv.refl

noncomputable def nSingle (x : G.NSub) (c : ℂ) : TwistedN := ofMA (MonoidAlgebra.single x c)
noncomputable def nCoeff (x : TwistedN) : G.NSub →₀ ℂ := (toMA x).coeff

noncomputable def coeffLin : TwistedN →ₗ[ℂ] (G.NSub →₀ ℂ) where
  toFun := nCoeff
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def liftLin {M : Type*} [AddCommMonoid M] [Module ℂ M] (f : G.NSub → M) :
    TwistedN →ₗ[ℂ] M :=
  (Finsupp.lsum ℂ (fun g => LinearMap.toSpanSingleton ℂ M (f g))).comp coeffLin

lemma liftLin_nSingle {M : Type*} [AddCommMonoid M] [Module ℂ M] (f : G.NSub → M)
    (g : G.NSub) (c : ℂ) : liftLin f (nSingle g c) = c • f g := by
  change (Finsupp.lsum ℂ (fun g => LinearMap.toSpanSingleton ℂ M (f g)))
    (Finsupp.single g c) = c • f g
  simp [Finsupp.lsum_single]

lemma nSingle_one : nSingle 1 1 = (1 : TwistedN) := rfl

lemma nSingle_mul (x y : G.NSub) : nSingle x 1 * nSingle y 1 = nSingle (x * y) 1 := by
  change ofMA (MonoidAlgebra.single x 1 * MonoidAlgebra.single y 1) =
    ofMA (MonoidAlgebra.single (x * y) 1)
  rw [MonoidAlgebra.single_mul_single, mul_one]

lemma smul_nSingle (c d : ℂ) (x : G.NSub) : c • nSingle x d = nSingle x (c * d) := by
  change ofMA (c • MonoidAlgebra.single x d) = ofMA (MonoidAlgebra.single x (c * d))
  rw [MonoidAlgebra.smul_single, smul_eq_mul]

lemma linearMap_ext {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f₁ f₂ : TwistedN →ₗ[ℂ] M} (h : ∀ x : G.NSub, f₁ (nSingle x 1) = f₂ (nSingle x 1)) :
    f₁ = f₂ := by
  ext y
  refine MonoidAlgebra.induction_linear (motive := fun z => f₁ (ofMA z) = f₂ (ofMA z))
    (toMA y) (by rw [map_zero, map_zero, map_zero])
    (fun u v hu hv => by rw [map_add, map_add, map_add, hu, hv]) (fun g c => ?_)
  have hc : nSingle g c = c • nSingle g 1 := by rw [smul_nSingle, mul_one]
  change f₁ (nSingle g c) = f₂ (nSingle g c)
  rw [hc, map_smul, map_smul, h g]

lemma mul_comm' (x y : TwistedN) : x * y = y * x := by
  have heq : LinearMap.mul ℂ TwistedN = (LinearMap.mul ℂ TwistedN).flip := by
    apply linearMap_ext; intro g₁; apply linearMap_ext; intro g₂
    simp only [LinearMap.flip_apply, LinearMap.mul_apply', nSingle_mul, G.NSub_comm]
  have := LinearMap.congr_fun (LinearMap.congr_fun heq x) y
  simpa only [LinearMap.flip_apply, LinearMap.mul_apply'] using this

lemma sum_nSingle (x : TwistedN) :
    ∑ g ∈ (nCoeff x).support, nSingle g (nCoeff x g) = x :=
  MonoidAlgebra.sum_coeff_single (toMA x)

noncomputable def ePN : TwistedN := (1 / 2 : ℂ) • (1 + nSingle aN 1)
noncomputable def eMN : TwistedN := (1 / 2 : ℂ) • (1 - nSingle aN 1)

lemma ePN_add_eMN : ePN + eMN = 1 := by
  simp only [ePN, eMN, ← smul_add, add_add_sub_cancel, ← two_smul ℂ (1 : TwistedN), smul_smul]
  norm_num

lemma ePN_sq : ePN * ePN = ePN := by
  simp only [ePN, smul_mul_smul_comm]
  have h : (1 + nSingle aN 1) * (1 + nSingle aN 1) = (2 : ℂ) • (1 + nSingle aN 1) := by
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, nSingle_mul, aN_sq, nSingle_one,
      two_smul]
    abel
  rw [h, smul_smul]; norm_num

lemma eMN_sq : eMN * eMN = eMN := by
  simp only [eMN, smul_mul_smul_comm]
  have h : (1 - nSingle aN 1) * (1 - nSingle aN 1) = (2 : ℂ) • (1 - nSingle aN 1) := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, nSingle_mul, aN_sq, nSingle_one,
      two_smul]
    abel
  rw [h, smul_smul]; norm_num

lemma ePN_mul_eMN : ePN * eMN = 0 := by
  simp only [ePN, eMN, smul_mul_smul_comm]
  have h : (1 + nSingle aN 1) * (1 - nSingle aN 1) = 0 := by
    rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, nSingle_mul, aN_sq, nSingle_one]; abel
  rw [h, smul_zero]

lemma eMN_mul_ePN : eMN * ePN = 0 := by rw [mul_comm', ePN_mul_eMN]

noncomputable def nComul : TwistedN →ₗ[ℂ] TwistedN ⊗[ℂ] TwistedN :=
  liftLin (fun x : G.NSub =>
    (ePN * nSingle x 1) ⊗ₜ[ℂ] nSingle x 1 +
    (eMN * nSingle x 1) ⊗ₜ[ℂ] nSingle (bConjN x) 1)

noncomputable def nCounit : TwistedN →ₗ[ℂ] ℂ :=
  liftLin (fun _ : G.NSub => (1 : ℂ))

noncomputable def nAntipode : TwistedN →ₗ[ℂ] TwistedN :=
  liftLin (fun x : G.NSub =>
    ePN * nSingle x⁻¹ 1 + eMN * nSingle (bConjN x⁻¹) 1)

lemma nComul_single (x : G.NSub) :
    nComul (nSingle x 1) =
      (ePN * nSingle x 1) ⊗ₜ[ℂ] nSingle x 1 +
      (eMN * nSingle x 1) ⊗ₜ[ℂ] nSingle (bConjN x) 1 := by
  rw [nComul, liftLin_nSingle, one_smul]

lemma nCounit_single (x : G.NSub) (c : ℂ) : nCounit (nSingle x c) = c := by
  rw [nCounit, liftLin_nSingle, smul_eq_mul, mul_one]

lemma nAntipode_single (x : G.NSub) :
    nAntipode (nSingle x 1) = ePN * nSingle x⁻¹ 1 + eMN * nSingle (bConjN x⁻¹) 1 := by
  rw [nAntipode, liftLin_nSingle, one_smul]

lemma nComul_one : nComul 1 = 1 := by
  rw [← nSingle_one, nComul_single, map_one, nSingle_one, mul_one, mul_one,
    ← TensorProduct.add_tmul, ePN_add_eMN]
  rfl

lemma nComul_mul (x y : TwistedN) : nComul (x * y) = nComul x * nComul y := by
  have heq : (LinearMap.mul ℂ TwistedN).compr₂ nComul =
      (LinearMap.mul ℂ (TwistedN ⊗[ℂ] TwistedN)).compl₁₂ nComul nComul := by
    apply linearMap_ext; intro g₁; apply linearMap_ext; intro g₂
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
    rw [nSingle_mul, nComul_single, nComul_single, nComul_single, map_mul,
      add_mul, mul_add, mul_add]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, nSingle_mul]
    have h1 : (ePN * nSingle g₁ 1) * (ePN * nSingle g₂ 1) = ePN * nSingle (g₁ * g₂) 1 := by
      rw [← mul_assoc, mul_comm' (ePN * nSingle g₁ 1) ePN, ← mul_assoc, ePN_sq, mul_assoc,
        nSingle_mul]
    have h2 : (ePN * nSingle g₁ 1) * (eMN * nSingle g₂ 1) = 0 := by
      rw [← mul_assoc, mul_comm' (ePN * nSingle g₁ 1) eMN, ← mul_assoc, eMN_mul_ePN, zero_mul,
        zero_mul]
    have h3 : (eMN * nSingle g₁ 1) * (ePN * nSingle g₂ 1) = 0 := by
      rw [← mul_assoc, mul_comm' (eMN * nSingle g₁ 1) ePN, ← mul_assoc, ePN_mul_eMN, zero_mul,
        zero_mul]
    have h4 : (eMN * nSingle g₁ 1) * (eMN * nSingle g₂ 1) = eMN * nSingle (g₁ * g₂) 1 := by
      rw [← mul_assoc, mul_comm' (eMN * nSingle g₁ 1) eMN, ← mul_assoc, eMN_sq, mul_assoc,
        nSingle_mul]
    rw [h1, h2, h3, h4]
    simp only [TensorProduct.zero_tmul, add_zero, zero_add]
  have := LinearMap.congr_fun (LinearMap.congr_fun heq x) y
  simpa only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply'] using this

lemma nComul_aN : nComul (nSingle aN 1) = nSingle aN 1 ⊗ₜ[ℂ] nSingle aN 1 := by
  rw [nComul_single, bConjN_aN, ← TensorProduct.add_tmul, ← add_mul, ePN_add_eMN, one_mul]

lemma nComul_ePN : nComul ePN = ePN ⊗ₜ[ℂ] ePN + eMN ⊗ₜ[ℂ] eMN := by
  have h1 : nComul ePN = (1 / 2 : ℂ) • (1 ⊗ₜ[ℂ] 1 + nSingle aN 1 ⊗ₜ[ℂ] nSingle aN 1) := by
    rw [ePN, map_smul, map_add, nComul_one, nComul_aN]; rfl
  rw [h1]
  simp only [ePN, eMN, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, smul_add, smul_sub, smul_smul]
  have hhalf : ((1 / 2 : ℂ) * (1 / 2)) = (1 / 4 : ℂ) := by norm_num
  rw [hhalf]
  have h4 : ∀ u : TwistedN ⊗[ℂ] TwistedN, (1 / 4 : ℂ) • u + (1 / 4 : ℂ) • u = (1 / 2 : ℂ) • u :=
    fun u => by rw [← add_smul]; norm_num
  calc (1 / 2 : ℂ) • ((1 : TwistedN) ⊗ₜ[ℂ] 1) + (1 / 2 : ℂ) • (nSingle aN 1 ⊗ₜ[ℂ] nSingle aN 1)
      = ((1 / 4 : ℂ) • ((1 : TwistedN) ⊗ₜ[ℂ] 1) + (1 / 4 : ℂ) • ((1 : TwistedN) ⊗ₜ[ℂ] 1)) +
        ((1 / 4 : ℂ) • (nSingle aN 1 ⊗ₜ[ℂ] nSingle aN 1) +
         (1 / 4 : ℂ) • (nSingle aN 1 ⊗ₜ[ℂ] nSingle aN 1)) := by rw [h4, h4]
    _ = _ := by abel

lemma nComul_eMN : nComul eMN = ePN ⊗ₜ[ℂ] eMN + eMN ⊗ₜ[ℂ] ePN := by
  have h1 : nComul eMN = (1 / 2 : ℂ) • (1 ⊗ₜ[ℂ] 1 - nSingle aN 1 ⊗ₜ[ℂ] nSingle aN 1) := by
    rw [eMN, map_smul, map_sub, nComul_one, nComul_aN]; rfl
  rw [h1]
  simp only [ePN, eMN, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, smul_add, smul_sub, smul_smul]
  have hhalf : ((1 / 2 : ℂ) * (1 / 2)) = (1 / 4 : ℂ) := by norm_num
  rw [hhalf]
  have h4 : ∀ u : TwistedN ⊗[ℂ] TwistedN, (1 / 4 : ℂ) • u + (1 / 4 : ℂ) • u = (1 / 2 : ℂ) • u :=
    fun u => by rw [← add_smul]; norm_num
  calc (1 / 2 : ℂ) • ((1 : TwistedN) ⊗ₜ[ℂ] 1) - (1 / 2 : ℂ) • (nSingle aN 1 ⊗ₜ[ℂ] nSingle aN 1)
      = ((1 / 4 : ℂ) • ((1 : TwistedN) ⊗ₜ[ℂ] 1) + (1 / 4 : ℂ) • ((1 : TwistedN) ⊗ₜ[ℂ] 1)) -
        ((1 / 4 : ℂ) • (nSingle aN 1 ⊗ₜ[ℂ] nSingle aN 1) +
         (1 / 4 : ℂ) • (nSingle aN 1 ⊗ₜ[ℂ] nSingle aN 1)) := by rw [h4, h4]
    _ = _ := by abel

noncomputable instance : HopfAlgebra ℂ TwistedN where
  comul := nComul
  counit := nCounit
  antipode := nAntipode
  coassoc := by
    apply linearMap_ext; intro x
    simp only [LinearMap.comp_apply, nComul_single, map_add, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, nComul_mul, nComul_ePN, nComul_eMN, bConjN_involution]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul]
    have h0a : ∀ u : TwistedN, ePN * (eMN * u) = 0 := fun u => by
      rw [← mul_assoc, ePN_mul_eMN, zero_mul]
    have h0b : ∀ u : TwistedN, eMN * (ePN * u) = 0 := fun u => by
      rw [← mul_assoc, eMN_mul_ePN, zero_mul]
    have h1a : ∀ u : TwistedN, ePN * (ePN * u) = ePN * u := fun u => by
      rw [← mul_assoc, ePN_sq]
    have h1b : ∀ u : TwistedN, eMN * (eMN * u) = eMN * u := fun u => by
      rw [← mul_assoc, eMN_sq]
    simp only [h0a, h0b, h1a, h1b, TensorProduct.zero_tmul, add_zero, zero_add,
      TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul]
    abel
  rTensor_counit_comp_comul := by
    apply linearMap_ext; intro x
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply, nComul_single, map_add,
      LinearMap.rTensor_tmul]
    have hcP : nCounit (ePN * nSingle x 1) = 1 := by
      simp only [ePN, smul_mul_assoc, add_mul, one_mul, nSingle_mul, map_smul, map_add,
        nCounit_single]; norm_num
    have hcM : nCounit (eMN * nSingle x 1) = 0 := by
      simp only [eMN, smul_mul_assoc, sub_mul, one_mul, nSingle_mul, map_smul, map_sub,
        nCounit_single]; norm_num
    rw [hcP, hcM, TensorProduct.zero_tmul, add_zero]
  lTensor_counit_comp_comul := by
    apply linearMap_ext; intro x
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, nComul_single,
      map_add, LinearMap.lTensor_tmul, nCounit_single, ← TensorProduct.add_tmul, ← add_mul,
      ePN_add_eMN, one_mul]
  counit_one := by rw [← nSingle_one, nCounit_single]
  mul_compr₂_counit := by
    apply linearMap_ext; intro g₁; apply linearMap_ext; intro g₂
    simp [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, nSingle_mul, nCounit_single]
  comul_one := nComul_one
  mul_compr₂_comul := by
    apply linearMap_ext; intro g₁; apply linearMap_ext; intro g₂
    exact nComul_mul _ _
  mul_antipode_rTensor_comul := by
    apply linearMap_ext; intro x
    simp only [LinearMap.comp_apply, nCounit_single, Algebra.linearMap_apply, map_one,
      nComul_single, map_add, LinearMap.rTensor_tmul, LinearMap.mul'_apply]
    have ha1 : aN⁻¹ = aN := inv_eq_of_mul_eq_one_right aN_sq
    have he1 : ePN * nSingle aN 1 = ePN := by
      simp only [ePN, smul_mul_assoc, add_mul, one_mul, nSingle_mul, aN_sq, nSingle_one, add_comm]
    have he2 : eMN * nSingle aN 1 = -eMN := by
      simp only [eMN, smul_mul_assoc, sub_mul, one_mul, nSingle_mul, aN_sq, nSingle_one, ← smul_neg]
      congr 1; abel
    have hS_a : nAntipode (nSingle (aN * x) 1) =
        ePN * nSingle x⁻¹ 1 - eMN * nSingle (bConjN x⁻¹) 1 := by
      rw [nAntipode_single, mul_inv_rev, ha1, map_mul, bConjN_aN, ← nSingle_mul, ← nSingle_mul,
        mul_comm' (nSingle x⁻¹ 1), mul_comm' (nSingle (bConjN x⁻¹) 1), ← mul_assoc, ← mul_assoc,
        he1, he2, neg_mul, sub_eq_add_neg]
    have hSP : nAntipode (ePN * nSingle x 1) = ePN * nSingle x⁻¹ 1 := by
      have hexp : ePN * nSingle x 1 = (1 / 2 : ℂ) • (nSingle x 1 + nSingle (aN * x) 1) := by
        simp only [ePN, smul_mul_assoc, add_mul, one_mul, nSingle_mul]
      rw [hexp, map_smul, map_add, nAntipode_single, hS_a]
      have h3 : (ePN * nSingle x⁻¹ 1 + eMN * nSingle (bConjN x⁻¹) 1) +
          (ePN * nSingle x⁻¹ 1 - eMN * nSingle (bConjN x⁻¹) 1) =
          (2 : ℂ) • (ePN * nSingle x⁻¹ 1) := by rw [two_smul]; abel
      rw [h3, smul_smul]; norm_num
    have hSM : nAntipode (eMN * nSingle x 1) = eMN * nSingle (bConjN x⁻¹) 1 := by
      have hexp : eMN * nSingle x 1 = (1 / 2 : ℂ) • (nSingle x 1 - nSingle (aN * x) 1) := by
        simp only [eMN, smul_mul_assoc, sub_mul, one_mul, nSingle_mul]
      rw [hexp, map_smul, map_sub, nAntipode_single, hS_a]
      have h3 : (ePN * nSingle x⁻¹ 1 + eMN * nSingle (bConjN x⁻¹) 1) -
          (ePN * nSingle x⁻¹ 1 - eMN * nSingle (bConjN x⁻¹) 1) =
          (2 : ℂ) • (eMN * nSingle (bConjN x⁻¹) 1) := by rw [two_smul]; abel
      rw [h3, smul_smul]; norm_num
    rw [hSP, hSM, mul_assoc, nSingle_mul, inv_mul_cancel, nSingle_one, mul_one,
      mul_assoc, nSingle_mul, ← map_mul, inv_mul_cancel, map_one, nSingle_one, mul_one,
      ePN_add_eMN]
  mul_antipode_lTensor_comul := by
    apply linearMap_ext; intro x
    simp only [LinearMap.comp_apply, nCounit_single, Algebra.linearMap_apply, map_one,
      nComul_single, map_add, LinearMap.lTensor_tmul, LinearMap.mul'_apply, nAntipode_single,
      map_inv, bConjN_involution, mul_add]
    have h1 : (ePN * nSingle x 1) * (ePN * nSingle x⁻¹ 1) = ePN := by
      rw [← mul_assoc, mul_comm' (ePN * nSingle x 1) ePN, ← mul_assoc, ePN_sq, mul_assoc,
        nSingle_mul, mul_inv_cancel, nSingle_one, mul_one]
    have h2 : (ePN * nSingle x 1) * (eMN * nSingle (bConjN x)⁻¹ 1) = 0 := by
      rw [← mul_assoc, mul_comm' (ePN * nSingle x 1) eMN, ← mul_assoc, eMN_mul_ePN, zero_mul,
        zero_mul]
    have h3 : (eMN * nSingle x 1) * (ePN * nSingle (bConjN x)⁻¹ 1) = 0 := by
      rw [← mul_assoc, mul_comm' (eMN * nSingle x 1) ePN, ← mul_assoc, ePN_mul_eMN, zero_mul,
        zero_mul]
    have h4 : (eMN * nSingle x 1) * (eMN * nSingle x⁻¹ 1) = eMN := by
      rw [← mul_assoc, mul_comm' (eMN * nSingle x 1) eMN, ← mul_assoc, eMN_sq, mul_assoc,
        nSingle_mul, mul_inv_cancel, nSingle_one, mul_one]
    rw [h1, h2, h3, h4, add_zero, zero_add, ePN_add_eMN]

end TwistedN

/-! ### Part 2c: `IsLowerSemisolvable (Twisted G)` (3-step chain) -/

def mkBialgHom {A B : Type} [Ring A] [HopfAlgebra ℂ A] [Ring B] [HopfAlgebra ℂ B]
    (f : A →ₐ[ℂ] B)
    (hc : Coalgebra.counit (R := ℂ) ∘ₗ f.toLinearMap = Coalgebra.counit (R := ℂ))
    (hd : TensorProduct.map f.toLinearMap f.toLinearMap ∘ₗ Coalgebra.comul (R := ℂ) =
      Coalgebra.comul (R := ℂ) ∘ₗ f.toLinearMap) : BialgHom ℂ A B where
  toFun := f
  map_add' := f.map_add
  map_smul' := f.toLinearMap.map_smul'
  counit_comp := hc
  map_comp_comul := hd
  map_one' := f.map_one
  map_mul' := f.map_mul

lemma isLowerSemisolvable_of_trivial (H : Type) [Ring H] [HopfAlgebra ℂ H] [Nontrivial H]
    (htriv : IsTrivialHopf H) : IsLowerSemisolvable H := by
  let ι : BialgHom ℂ ℂ H :=
    mkBialgHom (Algebra.ofId ℂ H)
      (by apply LinearMap.ext; intro c; simp)
      (by
        apply LinearMap.ext; intro c
        simp [Algebra.algebraMap_eq_smul_one]
        rw [TensorProduct.smul_tmul']
        rfl)
  refine IsLowerSemisolvable.step H ℂ H ι (BialgHom.id ℂ H) ?_ Function.surjective_id ?_ ?_ htriv
    (IsLowerSemisolvable.base ℂ (Module.finrank_self ℂ))
  · exact RingHom.injective (algebraMap ℂ H)
  · intro h x hx
    rcases hx with ⟨c, rfl⟩
    change leftAdjoint H h (algebraMap ℂ H c) ∈ _ ∧ rightAdjoint H h (algebraMap ℂ H c) ∈ _
    have hL : leftAdjoint H h (algebraMap ℂ H c) =
        algebraMap ℂ H (c * Coalgebra.counit (R := ℂ) h) := by
      have hcomp : ∀ t : H ⊗[ℂ] H,
          TensorProduct.lift
            (LinearMap.mk₂ ℂ (fun a b : H => a * algebraMap ℂ H c * HopfAlgebra.antipode ℂ b)
              (fun a₁ a₂ b => by rw [add_mul, add_mul])
              (fun r a b => by rw [smul_mul_assoc, smul_mul_assoc])
              (fun a b₁ b₂ => by rw [map_add, mul_add])
              (fun r a b => by rw [map_smul, mul_smul_comm])) t =
          c • (LinearMap.mul' ℂ H (LinearMap.lTensor H (HopfAlgebra.antipode ℂ) t)) := by
        intro t
        refine TensorProduct.induction_on t (by simp) (fun a b => ?_) (fun u v hu hv => by
          simp [map_add, hu, hv, smul_add])
        simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.lTensor_tmul,
          LinearMap.mul'_apply, Algebra.commutes, Algebra.smul_def, mul_assoc]
      change TensorProduct.lift _ (Coalgebra.comul (R := ℂ) h) = _
      rw [hcomp]
      have hant := LinearMap.congr_fun (HopfAlgebra.mul_antipode_lTensor_comul (R := ℂ) (A := H)) h
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at hant
      rw [hant, Algebra.smul_def, map_mul]
    have hR : rightAdjoint H h (algebraMap ℂ H c) =
        algebraMap ℂ H (c * Coalgebra.counit (R := ℂ) h) := by
      have hcomp : ∀ t : H ⊗[ℂ] H,
          TensorProduct.lift
            (LinearMap.mk₂ ℂ (fun a b : H => HopfAlgebra.antipode ℂ a * algebraMap ℂ H c * b)
              (fun a₁ a₂ b => by rw [map_add, add_mul, add_mul])
              (fun r a b => by rw [map_smul, smul_mul_assoc, smul_mul_assoc])
              (fun a b₁ b₂ => by rw [mul_add])
              (fun r a b => by rw [mul_smul_comm])) t =
          c • (LinearMap.mul' ℂ H (LinearMap.rTensor H (HopfAlgebra.antipode ℂ) t)) := by
        intro t
        refine TensorProduct.induction_on t (by simp) (fun a b => ?_) (fun u v hu hv => by
          simp [map_add, hu, hv, smul_add])
        simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.rTensor_tmul,
          LinearMap.mul'_apply, Algebra.commutes, Algebra.smul_def, mul_assoc]
      change TensorProduct.lift _ (Coalgebra.comul (R := ℂ) h) = _
      rw [hcomp]
      have hant := LinearMap.congr_fun (HopfAlgebra.mul_antipode_rTensor_comul (R := ℂ) (A := H)) h
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at hant
      rw [hant, Algebra.smul_def, map_mul]
    rw [hL, hR]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · ext x
    simp only [RingHom.mem_ker, augIdeal]
    constructor
    · intro hx
      have hx0 : x = 0 := hx
      subst hx0; exact Ideal.zero_mem _
    · intro hx
      have hsub : {y : H | y ∈ ι.toAlgHom.range ∧ Coalgebra.counit (R := ℂ) y = 0} ⊆ {0} := by
        rintro y ⟨⟨c, rfl⟩, hc⟩
        have hce : (ι.toAlgHom c) = c • (1 : H) := by
          change algebraMap ℂ H c = c • (1 : H)
          rw [Algebra.algebraMap_eq_smul_one]
        change Coalgebra.counit (R := ℂ) (ι.toAlgHom c) = 0 at hc
        rw [hce, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one] at hc
        subst hc
        simp [hce]
      have := Ideal.span_mono hsub hx
      simpa using this

lemma monoidAlgebra_isCocomm (Q : Type) [Group Q] :
    Coalgebra.IsCocomm ℂ (MonoidAlgebra ℂ Q) := by
  refine ⟨?_⟩
  apply LinearMap.ext; intro x
  refine MonoidAlgebra.induction_linear x (by simp)
    (fun u v hu hv => by simp only [LinearMap.comp_apply, map_add] at hu hv ⊢; rw [hu, hv])
    (fun q c => ?_)
  simp [MonoidAlgebra.comul_single]

lemma ker_quotient_eq_augIdeal {Γ : Type} [Group Γ] [InvPair Γ]
    (M : Subgroup Γ) [M.Normal] (K : Subalgebra ℂ (Twisted Γ))
    (hK : ∀ x : Twisted Γ, x ∈ K ↔ ∀ g : Γ, Twisted.tCoeff x g ≠ 0 → g ∈ M) :
    RingHom.ker
      ((MonoidAlgebra.mapDomainAlgHom ℂ ℂ (QuotientGroup.mk' M)).comp Twisted.toMA.toAlgHom :
        Twisted Γ →ₐ[ℂ] MonoidAlgebra ℂ (Γ ⧸ M)) = augIdeal (Twisted Γ) K := by
  classical
  let f : Twisted Γ →ₐ[ℂ] MonoidAlgebra ℂ (Γ ⧸ M) :=
    (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (QuotientGroup.mk' M)).comp Twisted.toMA.toAlgHom
  have hf_single : ∀ g c, f (Twisted.tSingle g c) =
      MonoidAlgebra.single (QuotientGroup.mk' M g) c := fun g c => by
    change MonoidAlgebra.mapDomain (QuotientGroup.mk' M) (MonoidAlgebra.single g c) = _
    exact MonoidAlgebra.mapDomain_single
  ext x
  simp only [RingHom.mem_ker, augIdeal]
  constructor
  · intro hx
    have hsum : x = ∑ g ∈ (Twisted.tCoeff x).support, Twisted.tSingle g (Twisted.tCoeff x g) :=
      (Twisted.sum_tSingle x).symm
    have hcoset : ∀ q : Γ ⧸ M,
        (∑ g ∈ (Twisted.tCoeff x).support with QuotientGroup.mk g = q, Twisted.tCoeff x g) = 0 := by
      intro q
      have hfq := congrArg (fun u : MonoidAlgebra ℂ (Γ ⧸ M) => u.coeff q) hx
      simp only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hfq
      have hmap : (f x).coeff q =
          ∑ g ∈ (Twisted.tCoeff x).support with QuotientGroup.mk g = q, Twisted.tCoeff x g := by
        conv_lhs => rw [hsum]
        rw [map_sum]
        have hcs :
            (∑ g ∈ (Twisted.tCoeff x).support, f (Twisted.tSingle g (Twisted.tCoeff x g))).coeff q =
            ∑ g ∈ (Twisted.tCoeff x).support,
              (MonoidAlgebra.single (QuotientGroup.mk' M g) (Twisted.tCoeff x g)).coeff q := by
          simp only [hf_single, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        rw [hcs, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro g _
        simp only [MonoidAlgebra.coeff_single, QuotientGroup.mk'_apply]
        by_cases h : QuotientGroup.mk g = q
        · simp [h]
        · simp [h, Ne.symm h]
      rw [← hmap]; exact hfq
    rw [hsum]
    have hpart : ∑ g ∈ (Twisted.tCoeff x).support, Twisted.tSingle g (Twisted.tCoeff x g) =
        ∑ q ∈ (Twisted.tCoeff x).support.image (QuotientGroup.mk : Γ → Γ ⧸ M),
          ∑ g ∈ (Twisted.tCoeff x).support with QuotientGroup.mk g = q,
            Twisted.tSingle g (Twisted.tCoeff x g) := by
      rw [Finset.sum_fiberwise_of_maps_to (fun g hg => Finset.mem_image_of_mem _ hg)]
    rw [hpart]
    apply Ideal.sum_mem
    intro q hq
    obtain ⟨g₀, _, rfl⟩ := Finset.mem_image.mp hq
    have hzero := hcoset (QuotientGroup.mk g₀)
    have hrew :
        ∑ g ∈ (Twisted.tCoeff x).support with
            (QuotientGroup.mk g : Γ ⧸ M) = QuotientGroup.mk g₀,
          Twisted.tSingle g (Twisted.tCoeff x g) =
        Twisted.tSingle g₀ 1 *
          ∑ g ∈ (Twisted.tCoeff x).support with
              (QuotientGroup.mk g : Γ ⧸ M) = QuotientGroup.mk g₀,
            Twisted.tCoeff x g • (Twisted.tSingle (g₀⁻¹ * g) 1 - 1) := by
      rw [Finset.mul_sum]
      have hsub :
          ∑ g ∈ (Twisted.tCoeff x).support with
              (QuotientGroup.mk g : Γ ⧸ M) = QuotientGroup.mk g₀,
            Twisted.tSingle g₀ 1 * (Twisted.tCoeff x g • (Twisted.tSingle (g₀⁻¹ * g) 1 - 1)) =
          (∑ g ∈ (Twisted.tCoeff x).support with
              (QuotientGroup.mk g : Γ ⧸ M) = QuotientGroup.mk g₀,
            Twisted.tSingle g (Twisted.tCoeff x g)) -
          (∑ g ∈ (Twisted.tCoeff x).support with
              (QuotientGroup.mk g : Γ ⧸ M) = QuotientGroup.mk g₀,
            Twisted.tCoeff x g) • Twisted.tSingle g₀ 1 := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro g _
        rw [mul_smul_comm, mul_sub, mul_one, Twisted.tSingle_mul_one, mul_inv_cancel_left,
          smul_sub, Twisted.smul_tSingle, mul_one]
      rw [hsub, hzero, zero_smul, sub_zero]
    rw [hrew]
    apply Ideal.mul_mem_left
    apply Ideal.sum_mem
    intro g hg
    have hgq : QuotientGroup.mk g = QuotientGroup.mk g₀ := (Finset.mem_filter.mp hg).2
    have hmem : g₀⁻¹ * g ∈ M := QuotientGroup.eq.mp hgq.symm
    have hsm : Twisted.tCoeff x g • (Twisted.tSingle (g₀⁻¹ * g) 1 - 1) =
        algebraMap ℂ (Twisted Γ) (Twisted.tCoeff x g) * (Twisted.tSingle (g₀⁻¹ * g) 1 - 1) :=
      Algebra.smul_def _ _
    rw [hsm]
    apply Ideal.mul_mem_left
    apply Ideal.subset_span
    refine ⟨(hK _).mpr ?_, ?_⟩
    · intro k hk
      by_cases hk1 : k = g₀⁻¹ * g
      · rwa [hk1]
      · by_cases hk2 : k = 1
        · rw [hk2]; exact M.one_mem
        · exfalso; apply hk
          change (Finsupp.single (g₀⁻¹ * g) (1 : ℂ) k) - (Finsupp.single (1 : Γ) (1 : ℂ) k) = 0
          rw [Finsupp.single_eq_of_ne hk1, Finsupp.single_eq_of_ne hk2, sub_self]
    · change Twisted.tCounit (Twisted.tSingle (g₀⁻¹ * g) 1 - 1) = 0
      rw [map_sub, Twisted.tCounit_single, Twisted.tCounit_one, sub_self]
  · intro hx
    refine Submodule.span_induction ?_ (map_zero f)
      (fun u v _ _ hu hv => by rw [map_add, hu, hv, add_zero])
      (fun r u _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hx
    rintro y ⟨hyK, hyc⟩
    have hyM : ∀ g : Γ, Twisted.tCoeff y g ≠ 0 → g ∈ M := (hK y).mp hyK
    have hsum : y = ∑ g ∈ (Twisted.tCoeff y).support, Twisted.tSingle g (Twisted.tCoeff y g) :=
      (Twisted.sum_tSingle y).symm
    rw [hsum, map_sum]
    have hterm : ∀ g ∈ (Twisted.tCoeff y).support,
        f (Twisted.tSingle g (Twisted.tCoeff y g)) =
          MonoidAlgebra.single 1 (Twisted.tCoeff y g) := by
      intro g hg
      have hgM : g ∈ M := hyM g (Finsupp.mem_support_iff.mp hg)
      rw [hf_single, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).mpr hgM]
    rw [Finset.sum_congr rfl hterm]
    have hsumc : ∑ g ∈ (Twisted.tCoeff y).support, Twisted.tCoeff y g = 0 := by
      have : Twisted.tCounit y = ∑ g ∈ (Twisted.tCoeff y).support, Twisted.tCoeff y g := by
        conv_lhs => rw [hsum]
        rw [map_sum]
        exact Finset.sum_congr rfl (fun g _ => Twisted.tCounit_single g (Twisted.tCoeff y g))
      rw [← this]; exact hyc
    have hls : ∑ g ∈ (Twisted.tCoeff y).support,
        MonoidAlgebra.single (1 : Γ ⧸ M) (Twisted.tCoeff y g) =
        MonoidAlgebra.single 1 (∑ g ∈ (Twisted.tCoeff y).support, Twisted.tCoeff y g) :=
      (map_sum (MonoidAlgebra.lsingle (R := ℂ) (1 : Γ ⧸ M)) _ _).symm
    rw [hls, hsumc, MonoidAlgebra.single_zero]

lemma isLowerSemisolvable_twistedF1 : IsLowerSemisolvable (Twisted G.F1) := by
  have : Nontrivial TwistedN := ⟨⟨1, 0, fun h => by
    have := congrArg (fun u : TwistedN => TwistedN.nCoeff u 1) h
    have h1 : TwistedN.nCoeff (1 : TwistedN) 1 = 1 := by
      change (MonoidAlgebra.single (1 : G.NSub) (1 : ℂ)).coeff 1 = 1
      simp [MonoidAlgebra.coeff_single]
    have h0 : TwistedN.nCoeff (0 : TwistedN) 1 = 0 := rfl
    rw [h1, h0] at this
    exact one_ne_zero this⟩⟩
  have hN : IsLowerSemisolvable TwistedN :=
    isLowerSemisolvable_of_trivial TwistedN (Or.inl TwistedN.mul_comm')
  let ιAlg : TwistedN →ₐ[ℂ] Twisted G.F1 :=
    Twisted.ofMA.toAlgHom.comp
      ((MonoidAlgebra.mapDomainAlgHom ℂ ℂ G.NSub.subtype).comp TwistedN.toMA.toAlgHom)
  have hι_single : ∀ n : G.NSub, ιAlg (TwistedN.nSingle n 1) = Twisted.tSingle n.1 1 := fun n => by
    change Twisted.ofMA (MonoidAlgebra.mapDomain G.NSub.subtype (MonoidAlgebra.single n 1)) = _
    rw [MonoidAlgebra.mapDomain_single]; rfl
  let ι : BialgHom ℂ TwistedN (Twisted G.F1) :=
    mkBialgHom ιAlg
      (by
        apply TwistedN.linearMap_ext; intro n
        change Twisted.tCounit (ιAlg (TwistedN.nSingle n 1)) =
          TwistedN.nCounit (TwistedN.nSingle n 1)
        rw [hι_single, Twisted.tCounit_single, TwistedN.nCounit_single])
      (by
        apply TwistedN.linearMap_ext; intro n
        change TensorProduct.map ιAlg.toLinearMap ιAlg.toLinearMap
            (TwistedN.nComul (TwistedN.nSingle n 1)) =
          Twisted.tComul (ιAlg (TwistedN.nSingle n 1))
        symm
        rw [hι_single, Twisted.tComul_single_expand, TwistedN.nComul_single, map_add,
          TensorProduct.map_tmul, TensorProduct.map_tmul]
        have hιP : ιAlg TwistedN.ePN = Twisted.ePlus := by
          simp only [TwistedN.ePN, Twisted.ePlus, map_smul, map_add, map_one, hι_single]; rfl
        have hιM : ιAlg TwistedN.eMN = Twisted.eMinus := by
          simp only [TwistedN.eMN, Twisted.eMinus, map_smul, map_sub, map_one, hι_single]; rfl
        have hcommA : Twisted.tSingle n.1 (1 : ℂ) * Twisted.tA =
            Twisted.tA * Twisted.tSingle n.1 1 := by
          rw [Twisted.tA, Twisted.tSingle_mul_one, Twisted.tSingle_mul_one]
          exact congrArg (fun u : G.NSub => Twisted.tSingle u.1 (1 : ℂ)) (G.NSub_comm n aN)
        have hcommP : Twisted.tSingle n.1 (1 : ℂ) * Twisted.ePlus =
            Twisted.ePlus * Twisted.tSingle n.1 1 := by
          simp only [Twisted.ePlus, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one,
            one_mul]
          change (1 / 2 : ℂ) • (Twisted.tSingle n.1 1 + Twisted.tSingle n.1 1 * Twisted.tA) =
            (1 / 2 : ℂ) • (Twisted.tSingle n.1 1 + Twisted.tA * Twisted.tSingle n.1 1)
          rw [hcommA]
        have hcommM : Twisted.tSingle n.1 (1 : ℂ) * Twisted.eMinus =
            Twisted.eMinus * Twisted.tSingle n.1 1 := by
          simp only [Twisted.eMinus, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one,
            one_mul]
          change (1 / 2 : ℂ) • (Twisted.tSingle n.1 1 - Twisted.tSingle n.1 1 * Twisted.tA) =
            (1 / 2 : ℂ) • (Twisted.tSingle n.1 1 - Twisted.tA * Twisted.tSingle n.1 1)
          rw [hcommA]
        have h1 : Twisted.ePlus * Twisted.tSingle n.1 1 * Twisted.ePlus =
            Twisted.ePlus * Twisted.tSingle n.1 1 := by
          rw [mul_assoc, hcommP, ← mul_assoc, Twisted.ePlus_sq]
        have h2 : Twisted.ePlus * Twisted.tSingle n.1 1 * Twisted.eMinus = 0 := by
          rw [mul_assoc, hcommM, ← mul_assoc, Twisted.ePlus_mul_eMinus, zero_mul]
        have h3 : Twisted.eMinus * Twisted.tSingle n.1 1 * Twisted.ePlus = 0 := by
          rw [mul_assoc, hcommP, ← mul_assoc, Twisted.eMinus_mul_ePlus, zero_mul]
        have h4 : Twisted.eMinus * Twisted.tSingle n.1 1 * Twisted.eMinus =
            Twisted.eMinus * Twisted.tSingle n.1 1 := by
          rw [mul_assoc, hcommM, ← mul_assoc, Twisted.eMinus_sq]
        rw [h1, h2, h3, h4]
        simp only [TensorProduct.zero_tmul, add_zero]
        simp only [AlgHom.toLinearMap_apply, map_mul, hιP, hιM, hι_single]
        have hb2 : G.bF1⁻¹ = G.bF1 := inv_eq_of_mul_eq_one_right (Subtype.ext G.b_sq)
        have hbc : Twisted.tB * Twisted.tSingle n.1 1 * Twisted.tB =
            Twisted.tSingle (bConjN n).1 1 := by
          rw [Twisted.tB, Twisted.tSingle_mul_one, Twisted.tSingle_mul_one]
          change Twisted.tSingle (G.bF1 * n.1 * G.bF1) 1 = Twisted.tSingle (G.bF1 * n.1 * G.bF1⁻¹) 1
          rw [hb2]
        rw [hbc])
  let πAlg : Twisted G.F1 →ₐ[ℂ] MonoidAlgebra ℂ (G.F1 ⧸ G.NSub) :=
    (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (QuotientGroup.mk' G.NSub)).comp Twisted.toMA.toAlgHom
  have hπ_single : ∀ g : G.F1, πAlg (Twisted.tSingle g 1) =
      MonoidAlgebra.single (QuotientGroup.mk' G.NSub g) 1 := fun g => by
    change MonoidAlgebra.mapDomain (QuotientGroup.mk' G.NSub) (MonoidAlgebra.single g 1) = _
    exact MonoidAlgebra.mapDomain_single
  let π : BialgHom ℂ (Twisted G.F1) (MonoidAlgebra ℂ (G.F1 ⧸ G.NSub)) :=
    mkBialgHom πAlg
      (by
        apply Twisted.linearMap_ext; intro g
        change Coalgebra.counit (R := ℂ) (πAlg (Twisted.tSingle g 1)) =
          Twisted.tCounit (Twisted.tSingle g 1)
        rw [hπ_single, MonoidAlgebra.counit_single, Twisted.tCounit_single]; rfl)
      (by
        apply Twisted.linearMap_ext; intro g
        change TensorProduct.map πAlg.toLinearMap πAlg.toLinearMap
            (Twisted.tComul (Twisted.tSingle g 1)) =
          Coalgebra.comul (R := ℂ) (πAlg (Twisted.tSingle g 1))
        symm
        rw [hπ_single, MonoidAlgebra.comul_single, Twisted.tComul_single_expand]
        have hπa : πAlg Twisted.tA = 1 := by
          rw [Twisted.tA, hπ_single, QuotientGroup.mk'_apply]
          change MonoidAlgebra.single (QuotientGroup.mk G.aF1) (1 : ℂ) = 1
          rw [(QuotientGroup.eq_one_iff G.aF1).mpr G.aF1_mem_NSub]; rfl
        have hπP : πAlg Twisted.ePlus = 1 := by
          change πAlg ((1 / 2 : ℂ) • (1 + Twisted.tA)) = 1
          rw [map_smul, map_add, map_one, hπa, ← two_smul ℂ, smul_smul]
          norm_num
        have hπM : πAlg Twisted.eMinus = 0 := by
          change πAlg ((1 / 2 : ℂ) • (1 - Twisted.tA)) = 0
          rw [map_smul, map_sub, map_one, hπa, sub_self, smul_zero]
        simp only [map_add, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_mul, hπP, hπM,
          one_mul, mul_one, zero_mul, mul_zero, TensorProduct.zero_tmul, add_zero, hπ_single]
        rfl)
  have hrange : ∀ x : Twisted G.F1,
      x ∈ ι.toAlgHom.range ↔ ∀ g : G.F1, Twisted.tCoeff x g ≠ 0 → g ∈ G.NSub := by
    intro x
    constructor
    · rintro ⟨y, rfl⟩ g hg
      change (Finsupp.mapDomain G.NSub.subtype (TwistedN.nCoeff y)) g ≠ 0 at hg
      have hmem := Finsupp.mapDomain_support (f := G.NSub.subtype) (s := TwistedN.nCoeff y)
        (Finsupp.mem_support_iff.mpr hg)
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hmem
      exact n.2
    · intro hx
      refine ⟨TwistedN.ofMA (MonoidAlgebra.ofCoeff
        (Finsupp.comapDomain G.NSub.subtype (Twisted.tCoeff x)
          (G.NSub.subtype_injective.injOn))), ?_⟩
      apply Twisted.toMA.injective
      apply MonoidAlgebra.ext
      ext g
      change (Finsupp.mapDomain G.NSub.subtype
        (Finsupp.comapDomain G.NSub.subtype (Twisted.tCoeff x)
          (G.NSub.subtype_injective.injOn))) g =
        Twisted.tCoeff x g
      by_cases hg : g ∈ G.NSub
      · rw [show g = G.NSub.subtype ⟨g, hg⟩ from rfl,
          Finsupp.mapDomain_apply G.NSub.subtype_injective, Finsupp.comapDomain_apply]
      · have h0 : (Finsupp.mapDomain G.NSub.subtype
            (Finsupp.comapDomain G.NSub.subtype (Twisted.tCoeff x)
              (G.NSub.subtype_injective.injOn))) g = 0 :=
          Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨n, rfl⟩; exact hg n.2)
        rw [h0]
        by_contra hne
        exact hg (hx g (Ne.symm hne))
  refine IsLowerSemisolvable.step (Twisted G.F1) TwistedN (MonoidAlgebra ℂ (G.F1 ⧸ G.NSub))
    ι π ?_ ?_ ?_ ?_ (Or.inr (monoidAlgebra_isCocomm _)) hN
  · intro x₁ x₂ h
    have hc : Finsupp.mapDomain G.NSub.subtype (TwistedN.nCoeff x₁) =
        Finsupp.mapDomain G.NSub.subtype (TwistedN.nCoeff x₂) :=
      congrArg Twisted.tCoeff h
    have hce := Finsupp.mapDomain_injective G.NSub.subtype_injective hc
    apply TwistedN.toMA.injective
    exact MonoidAlgebra.ext hce
  · intro q
    let liftQ : G.F1 ⧸ G.NSub → G.F1 := Quotient.out
    refine ⟨Twisted.ofMA (MonoidAlgebra.ofCoeff (Finsupp.mapDomain liftQ q.coeff)), ?_⟩
    apply MonoidAlgebra.ext; ext u
    change (Finsupp.mapDomain (QuotientGroup.mk' G.NSub) (Finsupp.mapDomain liftQ q.coeff)) u =
      q.coeff u
    rw [← Finsupp.mapDomain_comp]
    have hid : (QuotientGroup.mk' G.NSub ∘ liftQ) = id := by
      funext v; exact Quotient.out_eq v
    rw [hid, Finsupp.mapDomain_id]
  · intro h x hx
    have hL_basis : ∀ g : G.F1, ∀ n : G.NSub,
        leftAdjoint (Twisted G.F1) (Twisted.tSingle g 1) (Twisted.tSingle n.1 1) ∈
          ι.toAlgHom.range := by
      intro g n
      change TensorProduct.lift _ (Twisted.tComul (Twisted.tSingle g 1)) ∈ _
      rw [Twisted.tComul_single_expand]
      simp only [map_add, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      have hcommA : Twisted.tSingle n.1 (1 : ℂ) * Twisted.tA =
          Twisted.tA * Twisted.tSingle n.1 1 := by
        rw [Twisted.tA, Twisted.tSingle_mul_one, Twisted.tSingle_mul_one]
        exact congrArg (fun u : G.NSub => Twisted.tSingle u.1 (1 : ℂ)) (G.NSub_comm n aN)
      have hcommP : Twisted.tSingle n.1 (1 : ℂ) * Twisted.ePlus =
          Twisted.ePlus * Twisted.tSingle n.1 1 := by
        simp only [Twisted.ePlus, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one,
          one_mul]
        change (1 / 2 : ℂ) • (Twisted.tSingle n.1 1 + Twisted.tSingle n.1 1 * Twisted.tA) =
          (1 / 2 : ℂ) • (Twisted.tSingle n.1 1 + Twisted.tA * Twisted.tSingle n.1 1)
        rw [hcommA]
      have hcommM : Twisted.tSingle n.1 (1 : ℂ) * Twisted.eMinus =
          Twisted.eMinus * Twisted.tSingle n.1 1 := by
        simp only [Twisted.eMinus, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one,
          one_mul]
        change (1 / 2 : ℂ) • (Twisted.tSingle n.1 1 - Twisted.tSingle n.1 1 * Twisted.tA) =
          (1 / 2 : ℂ) • (Twisted.tSingle n.1 1 - Twisted.tA * Twisted.tSingle n.1 1)
        rw [hcommA]
      change Twisted.ePlus * Twisted.tSingle g 1 * Twisted.ePlus * Twisted.tSingle n.1 1 *
          Twisted.tAntipode (Twisted.tSingle g 1) +
        Twisted.ePlus * Twisted.tSingle g 1 * Twisted.eMinus * Twisted.tSingle n.1 1 *
          Twisted.tAntipode (Twisted.tSingle g 1 * Twisted.tB) +
        Twisted.eMinus * Twisted.tSingle g 1 * Twisted.ePlus * Twisted.tSingle n.1 1 *
          Twisted.tAntipode (Twisted.tB * Twisted.tSingle g 1) +
        Twisted.eMinus * Twisted.tSingle g 1 * Twisted.eMinus * Twisted.tSingle n.1 1 *
          Twisted.tAntipode (Twisted.tB * Twisted.tSingle g 1 * Twisted.tB) ∈ _
      simp only [Twisted.tAntipode_mul, Twisted.tAntipode_tB, Twisted.tAntipode_single]
      have hmb : (Twisted.eMinus (Γ := G.F1)) * Twisted.tB * Twisted.tU = Twisted.eMinus := by
        rw [Twisted.eMinus_comm_tB, mul_assoc, Twisted.eMinus_mul_tU, ← mul_assoc,
          ← Twisted.eMinus_comm_tB, mul_assoc, Twisted.tB_sq, mul_one]
      have h1 : Twisted.ePlus * Twisted.tSingle g 1 * Twisted.ePlus * Twisted.tSingle n.1 1 *
          (Twisted.tU * Twisted.tSingle g⁻¹ 1 * Twisted.tU) =
          Twisted.ePlus * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 * Twisted.ePlus *
            Twisted.tSingle g⁻¹ 1 * Twisted.tU := by
        calc _ = Twisted.ePlus * Twisted.tSingle g 1 * (Twisted.ePlus * Twisted.tSingle n.1 1) *
              Twisted.tU * Twisted.tSingle g⁻¹ 1 * Twisted.tU := by simp only [mul_assoc]
          _ = Twisted.ePlus * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 *
              (Twisted.ePlus * Twisted.tU) * Twisted.tSingle g⁻¹ 1 * Twisted.tU := by
              rw [← hcommP]; simp only [mul_assoc]
          _ = _ := by rw [Twisted.ePlus_mul_tU]
      have h2 : Twisted.ePlus * Twisted.tSingle g 1 * Twisted.eMinus * Twisted.tSingle n.1 1 *
          (Twisted.tB * (Twisted.tU * Twisted.tSingle g⁻¹ 1 * Twisted.tU)) =
          Twisted.ePlus * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 * Twisted.eMinus *
            Twisted.tSingle g⁻¹ 1 * Twisted.tU := by
        calc _ = Twisted.ePlus * Twisted.tSingle g 1 * (Twisted.eMinus * Twisted.tSingle n.1 1) *
              Twisted.tB * Twisted.tU * Twisted.tSingle g⁻¹ 1 * Twisted.tU := by
              simp only [mul_assoc]
          _ = Twisted.ePlus * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 *
              (Twisted.eMinus * Twisted.tB * Twisted.tU) * Twisted.tSingle g⁻¹ 1 * Twisted.tU := by
              rw [← hcommM]; simp only [mul_assoc]
          _ = _ := by rw [hmb]
      have h3 : Twisted.eMinus * Twisted.tSingle g 1 * Twisted.ePlus * Twisted.tSingle n.1 1 *
          (Twisted.tU * Twisted.tSingle g⁻¹ 1 * Twisted.tU * Twisted.tB) =
          Twisted.eMinus * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 * Twisted.ePlus *
            Twisted.tSingle g⁻¹ 1 * Twisted.tU * Twisted.tB := by
        calc _ = Twisted.eMinus * Twisted.tSingle g 1 * (Twisted.ePlus * Twisted.tSingle n.1 1) *
              Twisted.tU * Twisted.tSingle g⁻¹ 1 * Twisted.tU * Twisted.tB := by
              simp only [mul_assoc]
          _ = Twisted.eMinus * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 *
              (Twisted.ePlus * Twisted.tU) * Twisted.tSingle g⁻¹ 1 * Twisted.tU * Twisted.tB := by
              rw [← hcommP]; simp only [mul_assoc]
          _ = _ := by rw [Twisted.ePlus_mul_tU]
      have h4 : Twisted.eMinus * Twisted.tSingle g 1 * Twisted.eMinus * Twisted.tSingle n.1 1 *
          (Twisted.tB * (Twisted.tU * Twisted.tSingle g⁻¹ 1 * Twisted.tU * Twisted.tB)) =
          Twisted.eMinus * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 * Twisted.eMinus *
            Twisted.tSingle g⁻¹ 1 * Twisted.tU * Twisted.tB := by
        calc _ = Twisted.eMinus * Twisted.tSingle g 1 * (Twisted.eMinus * Twisted.tSingle n.1 1) *
              Twisted.tB * Twisted.tU * Twisted.tSingle g⁻¹ 1 * Twisted.tU * Twisted.tB := by
              simp only [mul_assoc]
          _ = Twisted.eMinus * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 *
              (Twisted.eMinus * Twisted.tB * Twisted.tU) * Twisted.tSingle g⁻¹ 1 *
              Twisted.tU * Twisted.tB := by
              rw [← hcommM]; simp only [mul_assoc]
          _ = _ := by rw [hmb]
      rw [h1, h2, h3, h4]
      let m : G.NSub := ⟨g * n.1 * g⁻¹, G.instNormalNSub.conj_mem n.1 n.2 g⟩
      have hm_eq : Twisted.tSingle g 1 * Twisted.tSingle n.1 1 * Twisted.tSingle g⁻¹ 1 =
          Twisted.tSingle m.1 1 := by
        rw [Twisted.tSingle_mul_one, Twisted.tSingle_mul_one]
      have hmid : ∀ e : Twisted G.F1,
          e * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 * Twisted.ePlus *
            Twisted.tSingle g⁻¹ 1 +
          e * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 * Twisted.eMinus *
            Twisted.tSingle g⁻¹ 1 =
          e * Twisted.tSingle m.1 1 := by
        intro e
        calc _ = e * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 *
              (Twisted.ePlus + Twisted.eMinus) * Twisted.tSingle g⁻¹ 1 := by
              simp only [mul_add, add_mul]
          _ = e * (Twisted.tSingle g 1 * Twisted.tSingle n.1 1 * Twisted.tSingle g⁻¹ 1) := by
              rw [Twisted.ePlus_add_eMinus, mul_one]; simp only [mul_assoc]
          _ = e * Twisted.tSingle m.1 1 := by rw [hm_eq]
      have hcmA : Twisted.tSingle m.1 (1 : ℂ) * Twisted.tA =
          Twisted.tA * Twisted.tSingle m.1 1 := by
        rw [Twisted.tA, Twisted.tSingle_mul_one, Twisted.tSingle_mul_one]
        exact congrArg (fun u : G.NSub => Twisted.tSingle u.1 (1 : ℂ)) (G.NSub_comm m aN)
      have hcmP : Twisted.ePlus * Twisted.tSingle m.1 (1 : ℂ) =
          Twisted.tSingle m.1 1 * Twisted.ePlus := by
        simp only [Twisted.ePlus, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul,
          mul_one]
        change (1 / 2 : ℂ) • (Twisted.tSingle m.1 1 + Twisted.tA * Twisted.tSingle m.1 1) =
          (1 / 2 : ℂ) • (Twisted.tSingle m.1 1 + Twisted.tSingle m.1 1 * Twisted.tA)
        rw [hcmA]
      have hcmM : Twisted.eMinus * Twisted.tSingle m.1 (1 : ℂ) =
          Twisted.tSingle m.1 1 * Twisted.eMinus := by
        simp only [Twisted.eMinus, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul,
          mul_one]
        change (1 / 2 : ℂ) • (Twisted.tSingle m.1 1 - Twisted.tA * Twisted.tSingle m.1 1) =
          (1 / 2 : ℂ) • (Twisted.tSingle m.1 1 - Twisted.tSingle m.1 1 * Twisted.tA)
        rw [hcmA]
      have hsum :
          Twisted.ePlus * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 * Twisted.ePlus *
            Twisted.tSingle g⁻¹ 1 * Twisted.tU +
          Twisted.ePlus * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 * Twisted.eMinus *
            Twisted.tSingle g⁻¹ 1 * Twisted.tU +
          Twisted.eMinus * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 * Twisted.ePlus *
            Twisted.tSingle g⁻¹ 1 * Twisted.tU * Twisted.tB +
          Twisted.eMinus * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 * Twisted.eMinus *
            Twisted.tSingle g⁻¹ 1 * Twisted.tU * Twisted.tB =
          Twisted.tSingle m.1 1 := by
        have hstep1 :
            Twisted.ePlus * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 * Twisted.ePlus *
              Twisted.tSingle g⁻¹ 1 * Twisted.tU +
            Twisted.ePlus * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 * Twisted.eMinus *
              Twisted.tSingle g⁻¹ 1 * Twisted.tU =
            Twisted.ePlus * Twisted.tSingle m.1 1 * Twisted.tU := by
          rw [← add_mul, hmid]
        have hstep2 :
            Twisted.eMinus * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 * Twisted.ePlus *
              Twisted.tSingle g⁻¹ 1 * Twisted.tU * Twisted.tB +
            Twisted.eMinus * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 * Twisted.eMinus *
              Twisted.tSingle g⁻¹ 1 * Twisted.tU * Twisted.tB =
            Twisted.eMinus * Twisted.tSingle m.1 1 * Twisted.tU * Twisted.tB := by
          rw [← add_mul, ← add_mul, hmid]
        rw [add_assoc (Twisted.ePlus * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 * Twisted.ePlus *
            Twisted.tSingle g⁻¹ 1 * Twisted.tU +
          Twisted.ePlus * Twisted.tSingle g 1 * Twisted.tSingle n.1 1 * Twisted.eMinus *
            Twisted.tSingle g⁻¹ 1 * Twisted.tU), hstep1, hstep2]
        have hp1 : Twisted.ePlus * Twisted.tSingle m.1 1 * Twisted.tU =
            Twisted.ePlus * Twisted.tSingle m.1 1 := by
          rw [hcmP, mul_assoc, Twisted.ePlus_mul_tU, ← hcmP]
        have hp2 : Twisted.eMinus * Twisted.tSingle m.1 1 * Twisted.tU * Twisted.tB =
            Twisted.eMinus * Twisted.tSingle m.1 1 := by
          calc Twisted.eMinus * Twisted.tSingle m.1 1 * Twisted.tU * Twisted.tB
              = Twisted.tSingle m.1 1 * (Twisted.eMinus * Twisted.tU) * Twisted.tB := by
                rw [hcmM]; simp only [mul_assoc]
            _ = Twisted.tSingle m.1 1 * (Twisted.eMinus * Twisted.tB) * Twisted.tB := by
                rw [Twisted.eMinus_mul_tU]
            _ = (Twisted.tSingle m.1 1 * Twisted.eMinus) * (Twisted.tB * Twisted.tB) := by
                simp only [mul_assoc]
            _ = Twisted.eMinus * Twisted.tSingle m.1 1 := by
                rw [Twisted.tB_sq, mul_one, ← hcmM]
        rw [hp1, hp2, ← add_mul, Twisted.ePlus_add_eMinus, one_mul]
      rw [hsum]
      exact ⟨TwistedN.nSingle m 1, hι_single m⟩
    have hR_basis : ∀ g : G.F1, ∀ n : G.NSub,
        rightAdjoint (Twisted G.F1) (Twisted.tSingle g 1) (Twisted.tSingle n.1 1) ∈
          ι.toAlgHom.range := by
      intro g n
      change TensorProduct.lift _ (Twisted.tComul (Twisted.tSingle g 1)) ∈ _
      rw [Twisted.tComul_single_expand]
      simp only [map_add, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      change Twisted.tAntipode (Twisted.ePlus * Twisted.tSingle g 1 * Twisted.ePlus) *
          Twisted.tSingle n.1 1 * Twisted.tSingle g 1 +
        Twisted.tAntipode (Twisted.ePlus * Twisted.tSingle g 1 * Twisted.eMinus) *
          Twisted.tSingle n.1 1 * (Twisted.tSingle g 1 * Twisted.tB) +
        Twisted.tAntipode (Twisted.eMinus * Twisted.tSingle g 1 * Twisted.ePlus) *
          Twisted.tSingle n.1 1 * (Twisted.tB * Twisted.tSingle g 1) +
        Twisted.tAntipode (Twisted.eMinus * Twisted.tSingle g 1 * Twisted.eMinus) *
          Twisted.tSingle n.1 1 * (Twisted.tB * Twisted.tSingle g 1 * Twisted.tB) ∈ _
      simp only [Twisted.tAntipode_mul, Twisted.tAntipode_ePlus, Twisted.tAntipode_eMinus,
        Twisted.tAntipode_single]
      have hmem_P : Twisted.ePlus ∈ ι.toAlgHom.range := ⟨TwistedN.ePN, by
        change ιAlg TwistedN.ePN = Twisted.ePlus
        simp only [TwistedN.ePN, Twisted.ePlus, map_smul, map_add, map_one, hι_single]; rfl⟩
      have hmem_M : Twisted.eMinus ∈ ι.toAlgHom.range := ⟨TwistedN.eMN, by
        change ιAlg TwistedN.eMN = Twisted.eMinus
        simp only [TwistedN.eMN, Twisted.eMinus, map_smul, map_sub, map_one, hι_single]; rfl⟩
      have hconj_in : ∀ (k : G.F1) (v : Twisted G.F1), v ∈ ι.toAlgHom.range →
          Twisted.tSingle k 1 * v * Twisted.tSingle k⁻¹ 1 ∈ ι.toAlgHom.range := by
        intro k v hv
        rcases hv with ⟨y, rfl⟩
        have hys : y = ∑ m ∈ (TwistedN.nCoeff y).support,
            TwistedN.nCoeff y m • TwistedN.nSingle m 1 := by
          conv_lhs => rw [← TwistedN.sum_nSingle y]
          exact Finset.sum_congr rfl (fun m _ => by rw [TwistedN.smul_nSingle, mul_one])
        change Twisted.tSingle k 1 * ιAlg y * Twisted.tSingle k⁻¹ 1 ∈ _
        rw [hys, map_sum, Finset.mul_sum, Finset.sum_mul]
        apply Subalgebra.sum_mem; intro m _
        rw [map_smul, hι_single, mul_smul_comm, smul_mul_assoc,
          Twisted.tSingle_mul_one, Twisted.tSingle_mul_one]
        apply Subalgebra.smul_mem
        exact ⟨TwistedN.nSingle ⟨k * m.1 * k⁻¹, G.instNormalNSub.conj_mem m.1 m.2 k⟩ 1,
          hι_single _⟩
      have hb2 : G.bF1⁻¹ = G.bF1 := inv_eq_of_mul_eq_one_right (Subtype.ext G.b_sq)
      have hbn : Twisted.tB * Twisted.tSingle n.1 1 * Twisted.tB ∈ ι.toAlgHom.range := by
        have h := hconj_in G.bF1 (Twisted.tSingle n.1 1) ⟨TwistedN.nSingle n 1, hι_single n⟩
        rwa [hb2] at h
      have hT1 : Twisted.ePlus * (Twisted.tU * Twisted.tSingle g⁻¹ 1 * Twisted.tU *
          Twisted.ePlus) * Twisted.tSingle n.1 1 * Twisted.tSingle g 1 =
          Twisted.ePlus *
            (Twisted.tSingle g⁻¹ 1 * (Twisted.ePlus * Twisted.tSingle n.1 1) *
              Twisted.tSingle g 1) := by
        calc _ = (Twisted.ePlus * Twisted.tU) * Twisted.tSingle g⁻¹ 1 *
              (Twisted.tU * Twisted.ePlus) * Twisted.tSingle n.1 1 * Twisted.tSingle g 1 := by
              simp only [mul_assoc]
          _ = _ := by rw [Twisted.ePlus_mul_tU, Twisted.tU_mul_ePlus]; simp only [mul_assoc]
      have hT2 : Twisted.eMinus * (Twisted.tU * Twisted.tSingle g⁻¹ 1 * Twisted.tU *
          Twisted.ePlus) * Twisted.tSingle n.1 1 * (Twisted.tSingle g 1 * Twisted.tB) =
          Twisted.eMinus * (Twisted.tB *
            (Twisted.tSingle g⁻¹ 1 * (Twisted.ePlus * Twisted.tSingle n.1 1) *
              Twisted.tSingle g 1) * Twisted.tB) := by
        calc _ = (Twisted.eMinus * Twisted.tU) * Twisted.tSingle g⁻¹ 1 *
              (Twisted.tU * Twisted.ePlus) * Twisted.tSingle n.1 1 * Twisted.tSingle g 1 *
              Twisted.tB := by simp only [mul_assoc]
          _ = _ := by rw [Twisted.eMinus_mul_tU, Twisted.tU_mul_ePlus]; simp only [mul_assoc]
      have hT3 : Twisted.ePlus * (Twisted.tU * Twisted.tSingle g⁻¹ 1 * Twisted.tU *
          Twisted.eMinus) * Twisted.tSingle n.1 1 * (Twisted.tB * Twisted.tSingle g 1) =
          Twisted.ePlus *
            (Twisted.tSingle g⁻¹ 1 *
              (Twisted.eMinus * (Twisted.tB * Twisted.tSingle n.1 1 * Twisted.tB)) *
              Twisted.tSingle g 1) := by
        calc _ = (Twisted.ePlus * Twisted.tU) * Twisted.tSingle g⁻¹ 1 *
              (Twisted.tU * Twisted.eMinus) * Twisted.tSingle n.1 1 * Twisted.tB *
              Twisted.tSingle g 1 := by simp only [mul_assoc]
          _ = _ := by rw [Twisted.ePlus_mul_tU, Twisted.tU_mul_eMinus]; simp only [mul_assoc]
      have hT4 : Twisted.eMinus * (Twisted.tU * Twisted.tSingle g⁻¹ 1 * Twisted.tU *
          Twisted.eMinus) * Twisted.tSingle n.1 1 *
          (Twisted.tB * Twisted.tSingle g 1 * Twisted.tB) =
          Twisted.eMinus * (Twisted.tB *
            (Twisted.tSingle g⁻¹ 1 *
              (Twisted.eMinus * (Twisted.tB * Twisted.tSingle n.1 1 * Twisted.tB)) *
              Twisted.tSingle g 1) * Twisted.tB) := by
        calc _ = (Twisted.eMinus * Twisted.tU) * Twisted.tSingle g⁻¹ 1 *
              (Twisted.tU * Twisted.eMinus) * Twisted.tSingle n.1 1 * Twisted.tB *
              Twisted.tSingle g 1 * Twisted.tB := by simp only [mul_assoc]
          _ = _ := by rw [Twisted.eMinus_mul_tU, Twisted.tU_mul_eMinus]; simp only [mul_assoc]
      rw [hT1, hT2, hT3, hT4]
      have hW1 : Twisted.tSingle g⁻¹ 1 * (Twisted.ePlus * Twisted.tSingle n.1 1) *
          Twisted.tSingle g 1 ∈ ι.toAlgHom.range := by
        have h := hconj_in g⁻¹ (Twisted.ePlus * Twisted.tSingle n.1 1)
          (Subalgebra.mul_mem _ hmem_P ⟨TwistedN.nSingle n 1, hι_single n⟩)
        simpa using h
      have hW2 : Twisted.tSingle g⁻¹ 1 *
          (Twisted.eMinus * (Twisted.tB * Twisted.tSingle n.1 1 * Twisted.tB)) *
          Twisted.tSingle g 1 ∈ ι.toAlgHom.range := by
        have h := hconj_in g⁻¹ _ (Subalgebra.mul_mem _ hmem_M hbn)
        simpa using h
      have hBW1 : Twisted.tB * (Twisted.tSingle g⁻¹ 1 *
          (Twisted.ePlus * Twisted.tSingle n.1 1) * Twisted.tSingle g 1) *
          Twisted.tB ∈ ι.toAlgHom.range := by
        have h := hconj_in G.bF1 _ hW1; rwa [hb2] at h
      have hBW2 : Twisted.tB * (Twisted.tSingle g⁻¹ 1 *
          (Twisted.eMinus * (Twisted.tB * Twisted.tSingle n.1 1 * Twisted.tB)) *
          Twisted.tSingle g 1) * Twisted.tB ∈ ι.toAlgHom.range := by
        have h := hconj_in G.bF1 _ hW2; rwa [hb2] at h
      exact Subalgebra.add_mem _
        (Subalgebra.add_mem _
          (Subalgebra.add_mem _ (Subalgebra.mul_mem _ hmem_P hW1)
            (Subalgebra.mul_mem _ hmem_M hBW1))
          (Subalgebra.mul_mem _ hmem_P hW2))
        (Subalgebra.mul_mem _ hmem_M hBW2)
    rcases hx with ⟨y, rfl⟩
    have hhs : h = ∑ g ∈ (Twisted.tCoeff h).support, Twisted.tCoeff h g • Twisted.tSingle g 1 := by
      conv_lhs => rw [← Twisted.sum_tSingle h]
      exact Finset.sum_congr rfl (fun g _ => by rw [Twisted.smul_tSingle, mul_one])
    have hys : ιAlg y = ∑ n ∈ (TwistedN.nCoeff y).support,
        TwistedN.nCoeff y n • Twisted.tSingle n.1 1 := by
      conv_lhs => rw [← TwistedN.sum_nSingle y]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun n _ => by
        rw [show TwistedN.nSingle n (TwistedN.nCoeff y n) =
          TwistedN.nCoeff y n • TwistedN.nSingle n 1 by rw [TwistedN.smul_nSingle, mul_one],
          map_smul, hι_single])
    have hL_add_h : ∀ h₁ h₂ v,
        leftAdjoint (Twisted G.F1) (h₁ + h₂) v =
          leftAdjoint (Twisted G.F1) h₁ v + leftAdjoint (Twisted G.F1) h₂ v := fun h₁ h₂ v => by
      simp [leftAdjoint, map_add]
    have hL_smul_h : ∀ (c : ℂ) h₁ v,
        leftAdjoint (Twisted G.F1) (c • h₁) v = c • leftAdjoint (Twisted G.F1) h₁ v :=
      fun c h₁ v => by simp [leftAdjoint, map_smul]
    have hR_add_h : ∀ h₁ h₂ v,
        rightAdjoint (Twisted G.F1) (h₁ + h₂) v =
          rightAdjoint (Twisted G.F1) h₁ v + rightAdjoint (Twisted G.F1) h₂ v := fun h₁ h₂ v => by
      simp [rightAdjoint, map_add]
    have hR_smul_h : ∀ (c : ℂ) h₁ v,
        rightAdjoint (Twisted G.F1) (c • h₁) v = c • rightAdjoint (Twisted G.F1) h₁ v :=
      fun c h₁ v => by simp [rightAdjoint, map_smul]
    have hL_add_v : ∀ h₁ v₁ v₂,
        leftAdjoint (Twisted G.F1) h₁ (v₁ + v₂) =
          leftAdjoint (Twisted G.F1) h₁ v₁ + leftAdjoint (Twisted G.F1) h₁ v₂ := by
      intro h₁ v₁ v₂
      change TensorProduct.lift _ (Coalgebra.comul (R := ℂ) h₁) =
        TensorProduct.lift _ (Coalgebra.comul (R := ℂ) h₁) +
        TensorProduct.lift _ (Coalgebra.comul (R := ℂ) h₁)
      refine TensorProduct.induction_on (Coalgebra.comul (R := ℂ) h₁) (by simp)
        (fun u w => by simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, mul_add, add_mul])
        (fun s t hs ht => by simp only [map_add, hs, ht]; abel)
    have hL_smul_v : ∀ h₁ (c : ℂ) v,
        leftAdjoint (Twisted G.F1) h₁ (c • v) = c • leftAdjoint (Twisted G.F1) h₁ v := by
      intro h₁ c v
      change TensorProduct.lift _ (Coalgebra.comul (R := ℂ) h₁) =
        c • TensorProduct.lift _ (Coalgebra.comul (R := ℂ) h₁)
      refine TensorProduct.induction_on (Coalgebra.comul (R := ℂ) h₁) (by simp)
        (fun u w => by
          simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, mul_smul_comm, smul_mul_assoc])
        (fun s t hs ht => by simp only [map_add, hs, ht, smul_add])
    have hR_add_v : ∀ h₁ v₁ v₂,
        rightAdjoint (Twisted G.F1) h₁ (v₁ + v₂) =
          rightAdjoint (Twisted G.F1) h₁ v₁ + rightAdjoint (Twisted G.F1) h₁ v₂ := by
      intro h₁ v₁ v₂
      change TensorProduct.lift _ (Coalgebra.comul (R := ℂ) h₁) =
        TensorProduct.lift _ (Coalgebra.comul (R := ℂ) h₁) +
        TensorProduct.lift _ (Coalgebra.comul (R := ℂ) h₁)
      refine TensorProduct.induction_on (Coalgebra.comul (R := ℂ) h₁) (by simp)
        (fun u w => by simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, mul_add, add_mul])
        (fun s t hs ht => by simp only [map_add, hs, ht]; abel)
    have hR_smul_v : ∀ h₁ (c : ℂ) v,
        rightAdjoint (Twisted G.F1) h₁ (c • v) = c • rightAdjoint (Twisted G.F1) h₁ v := by
      intro h₁ c v
      change TensorProduct.lift _ (Coalgebra.comul (R := ℂ) h₁) =
        c • TensorProduct.lift _ (Coalgebra.comul (R := ℂ) h₁)
      refine TensorProduct.induction_on (Coalgebra.comul (R := ℂ) h₁) (by simp)
        (fun u w => by
          simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, mul_smul_comm, smul_mul_assoc])
        (fun s t hs ht => by simp only [map_add, hs, ht, smul_add])
    have hL_zero_h : ∀ v, leftAdjoint (Twisted G.F1) 0 v = 0 := fun v => by simp [leftAdjoint]
    have hL_zero_v : ∀ h₁, leftAdjoint (Twisted G.F1) h₁ 0 = 0 := by
      intro h₁
      change TensorProduct.lift _ (Coalgebra.comul (R := ℂ) h₁) = 0
      refine TensorProduct.induction_on (Coalgebra.comul (R := ℂ) h₁) (by simp)
        (fun u w => by simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, mul_zero, zero_mul])
        (fun s t hs ht => by rw [map_add, hs, ht, add_zero])
    have hR_zero_h : ∀ v, rightAdjoint (Twisted G.F1) 0 v = 0 := fun v => by simp [rightAdjoint]
    have hR_zero_v : ∀ h₁, rightAdjoint (Twisted G.F1) h₁ 0 = 0 := by
      intro h₁
      change TensorProduct.lift _ (Coalgebra.comul (R := ℂ) h₁) = 0
      refine TensorProduct.induction_on (Coalgebra.comul (R := ℂ) h₁) (by simp)
        (fun u w => by simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, mul_zero, zero_mul])
        (fun s t hs ht => by rw [map_add, hs, ht, add_zero])
    change leftAdjoint (Twisted G.F1) h (ιAlg y) ∈ ι.toAlgHom.range ∧
      rightAdjoint (Twisted G.F1) h (ιAlg y) ∈ ι.toAlgHom.range
    rw [hhs, hys]
    constructor
    · refine Finset.induction_on (Twisted.tCoeff h).support (by simp [hL_zero_h])
        (fun g s hgs ih => ?_)
      rw [Finset.sum_insert hgs, hL_add_h, hL_smul_h]
      apply Subalgebra.add_mem _ (Subalgebra.smul_mem _ _ _) ih
      refine Finset.induction_on (TwistedN.nCoeff y).support (by simp [hL_zero_v])
        (fun n t hnt ihn => ?_)
      rw [Finset.sum_insert hnt, hL_add_v, hL_smul_v]
      exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ (hL_basis g n) _) ihn
    · refine Finset.induction_on (Twisted.tCoeff h).support (by simp [hR_zero_h])
        (fun g s hgs ih => ?_)
      rw [Finset.sum_insert hgs, hR_add_h, hR_smul_h]
      apply Subalgebra.add_mem _ (Subalgebra.smul_mem _ _ _) ih
      refine Finset.induction_on (TwistedN.nCoeff y).support (by simp [hR_zero_v])
        (fun n t hnt ihn => ?_)
      rw [Finset.sum_insert hnt, hR_add_v, hR_smul_v]
      exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ (hR_basis g n) _) ihn
  · exact ker_quotient_eq_augIdeal G.NSub ι.toAlgHom.range hrange

lemma isLowerSemisolvable_twistedG : IsLowerSemisolvable (Twisted G) := by
  let ιAlg : Twisted G.F1 →ₐ[ℂ] Twisted G :=
    Twisted.ofMA.toAlgHom.comp
      ((MonoidAlgebra.mapDomainAlgHom ℂ ℂ G.F1.subtype).comp Twisted.toMA.toAlgHom)
  have hι_single : ∀ x : G.F1, ιAlg (Twisted.tSingle x 1) = Twisted.tSingle x.1 1 := fun x => by
    change Twisted.ofMA (MonoidAlgebra.mapDomain G.F1.subtype (MonoidAlgebra.single x 1)) = _
    rw [MonoidAlgebra.mapDomain_single]; rfl
  have hιP : ιAlg Twisted.ePlus = Twisted.ePlus := by
    simp only [Twisted.ePlus, map_smul, map_add, map_one, hι_single]; rfl
  have hιM : ιAlg Twisted.eMinus = Twisted.eMinus := by
    simp only [Twisted.eMinus, map_smul, map_sub, map_one, hι_single]; rfl
  have hιB : ιAlg Twisted.tB = Twisted.tB := by
    simp only [Twisted.tB, hι_single]; rfl
  let ι : BialgHom ℂ (Twisted G.F1) (Twisted G) :=
    mkBialgHom ιAlg
      (by
        apply Twisted.linearMap_ext; intro x
        change Twisted.tCounit (ιAlg (Twisted.tSingle x 1)) =
          Twisted.tCounit (Twisted.tSingle x 1)
        rw [hι_single, Twisted.tCounit_single, Twisted.tCounit_single])
      (by
        apply Twisted.linearMap_ext; intro x
        change TensorProduct.map ιAlg.toLinearMap ιAlg.toLinearMap
            (Twisted.tComul (Twisted.tSingle x 1)) =
          Twisted.tComul (ιAlg (Twisted.tSingle x 1))
        symm
        rw [hι_single, Twisted.tComul_single_expand, Twisted.tComul_single_expand]
        simp only [map_add, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_mul,
          hιP, hιM, hιB, hι_single])
  let πAlg : Twisted G →ₐ[ℂ] MonoidAlgebra ℂ (G ⧸ G.F1) :=
    (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (QuotientGroup.mk' G.F1)).comp Twisted.toMA.toAlgHom
  have hπ_single : ∀ g : G, πAlg (Twisted.tSingle g 1) =
      MonoidAlgebra.single (QuotientGroup.mk' G.F1 g) 1 := fun g => by
    change MonoidAlgebra.mapDomain (QuotientGroup.mk' G.F1) (MonoidAlgebra.single g 1) = _
    exact MonoidAlgebra.mapDomain_single
  let π : BialgHom ℂ (Twisted G) (MonoidAlgebra ℂ (G ⧸ G.F1)) :=
    mkBialgHom πAlg
      (by
        apply Twisted.linearMap_ext; intro g
        change Coalgebra.counit (R := ℂ) (πAlg (Twisted.tSingle g 1)) =
          Twisted.tCounit (Twisted.tSingle g 1)
        rw [hπ_single, MonoidAlgebra.counit_single, Twisted.tCounit_single]; rfl)
      (by
        apply Twisted.linearMap_ext; intro g
        change TensorProduct.map πAlg.toLinearMap πAlg.toLinearMap
            (Twisted.tComul (Twisted.tSingle g 1)) =
          Coalgebra.comul (R := ℂ) (πAlg (Twisted.tSingle g 1))
        symm
        rw [hπ_single, MonoidAlgebra.comul_single, Twisted.tComul_single_expand]
        have hπa : πAlg Twisted.tA = 1 := by
          rw [Twisted.tA, hπ_single, QuotientGroup.mk'_apply]
          change MonoidAlgebra.single (QuotientGroup.mk G.a) (1 : ℂ) = 1
          rw [(QuotientGroup.eq_one_iff G.a).mpr G.a_mem_F1]; rfl
        have hπP : πAlg Twisted.ePlus = 1 := by
          change πAlg ((1 / 2 : ℂ) • (1 + Twisted.tA)) = 1
          rw [map_smul, map_add, map_one, hπa, ← two_smul ℂ, smul_smul]
          norm_num
        have hπM : πAlg Twisted.eMinus = 0 := by
          change πAlg ((1 / 2 : ℂ) • (1 - Twisted.tA)) = 0
          rw [map_smul, map_sub, map_one, hπa, sub_self, smul_zero]
        simp only [map_add, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_mul, hπP, hπM,
          one_mul, mul_one, zero_mul, mul_zero, TensorProduct.zero_tmul, add_zero, hπ_single]
        rfl)
  have hrange : ∀ x : Twisted G,
      x ∈ ι.toAlgHom.range ↔ ∀ g : G, Twisted.tCoeff x g ≠ 0 → g ∈ G.F1 := by
    intro x
    constructor
    · rintro ⟨y, rfl⟩ g hg
      change (Finsupp.mapDomain G.F1.subtype (Twisted.tCoeff y)) g ≠ 0 at hg
      have hmem := Finsupp.mapDomain_support (f := G.F1.subtype) (s := Twisted.tCoeff y)
        (Finsupp.mem_support_iff.mpr hg)
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hmem
      exact n.2
    · intro hx
      refine ⟨Twisted.ofMA (MonoidAlgebra.ofCoeff
        (Finsupp.comapDomain G.F1.subtype (Twisted.tCoeff x)
          (G.F1.subtype_injective.injOn))), ?_⟩
      apply Twisted.toMA.injective
      apply MonoidAlgebra.ext; ext g
      change (Finsupp.mapDomain G.F1.subtype
        (Finsupp.comapDomain G.F1.subtype (Twisted.tCoeff x)
          (G.F1.subtype_injective.injOn))) g =
        Twisted.tCoeff x g
      by_cases hg : g ∈ G.F1
      · rw [show g = G.F1.subtype ⟨g, hg⟩ from rfl,
          Finsupp.mapDomain_apply G.F1.subtype_injective, Finsupp.comapDomain_apply]
      · have h0 : (Finsupp.mapDomain G.F1.subtype
            (Finsupp.comapDomain G.F1.subtype (Twisted.tCoeff x)
              (G.F1.subtype_injective.injOn))) g = 0 :=
          Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨n, rfl⟩; exact hg n.2)
        rw [h0]
        by_contra hne
        exact hg (hx g (Ne.symm hne))
  refine IsLowerSemisolvable.step (Twisted G) (Twisted G.F1) (MonoidAlgebra ℂ (G ⧸ G.F1))
    ι π ?_ ?_ ?_ ?_ (Or.inr (monoidAlgebra_isCocomm _)) isLowerSemisolvable_twistedF1
  · intro x₁ x₂ h
    have hc : Finsupp.mapDomain G.F1.subtype (Twisted.tCoeff x₁) =
        Finsupp.mapDomain G.F1.subtype (Twisted.tCoeff x₂) :=
      congrArg Twisted.tCoeff h
    have hce := Finsupp.mapDomain_injective G.F1.subtype_injective hc
    apply Twisted.toMA.injective
    exact MonoidAlgebra.ext hce
  · intro q
    let liftQ : G ⧸ G.F1 → G := Quotient.out
    refine ⟨Twisted.ofMA (MonoidAlgebra.ofCoeff (Finsupp.mapDomain liftQ q.coeff)), ?_⟩
    apply MonoidAlgebra.ext; ext u
    change (Finsupp.mapDomain (QuotientGroup.mk' G.F1) (Finsupp.mapDomain liftQ q.coeff)) u =
      q.coeff u
    rw [← Finsupp.mapDomain_comp]
    have hid : (QuotientGroup.mk' G.F1 ∘ liftQ) = id := by
      funext v; exact Quotient.out_eq v
    rw [hid, Finsupp.mapDomain_id]
  · have hmemP : Twisted.ePlus ∈ ι.toAlgHom.range := ⟨Twisted.ePlus, hιP⟩
    have hmemM : Twisted.eMinus ∈ ι.toAlgHom.range := ⟨Twisted.eMinus, hιM⟩
    have hmemB : Twisted.tB ∈ ι.toAlgHom.range := ⟨Twisted.tB, hιB⟩
    have hmemU : Twisted.tU ∈ ι.toAlgHom.range :=
      Subalgebra.add_mem _ hmemP (Subalgebra.mul_mem _ hmemM hmemB)
    have hconj : ∀ (g : G) (v : Twisted G), v ∈ ι.toAlgHom.range →
        Twisted.tSingle g 1 * v * Twisted.tSingle g⁻¹ 1 ∈ ι.toAlgHom.range := by
      intro g v hv
      rcases hv with ⟨y, rfl⟩
      have hys : y = ∑ m ∈ (Twisted.tCoeff y).support,
          Twisted.tCoeff y m • Twisted.tSingle m 1 := by
        conv_lhs => rw [← Twisted.sum_tSingle y]
        exact Finset.sum_congr rfl (fun m _ => by rw [Twisted.smul_tSingle, mul_one])
      change Twisted.tSingle g 1 * ιAlg y * Twisted.tSingle g⁻¹ 1 ∈ _
      rw [hys, map_sum, Finset.mul_sum, Finset.sum_mul]
      apply Subalgebra.sum_mem; intro m _
      rw [map_smul, hι_single, mul_smul_comm, smul_mul_assoc,
        Twisted.tSingle_mul_one, Twisted.tSingle_mul_one]
      apply Subalgebra.smul_mem
      exact ⟨Twisted.tSingle ⟨g * m.1 * g⁻¹, G.instNormalF1.conj_mem m.1 m.2 g⟩ 1, hι_single _⟩
    have hL_basis : ∀ (g : G) (v : Twisted G), v ∈ ι.toAlgHom.range →
        leftAdjoint (Twisted G) (Twisted.tSingle g 1) v ∈ ι.toAlgHom.range := by
      intro g v hv
      change TensorProduct.lift _ (Twisted.tComul (Twisted.tSingle g 1)) ∈ _
      rw [Twisted.tComul_single_expand]
      simp only [map_add, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      change Twisted.ePlus * Twisted.tSingle g 1 * Twisted.ePlus * v *
          Twisted.tAntipode (Twisted.tSingle g 1) +
        Twisted.ePlus * Twisted.tSingle g 1 * Twisted.eMinus * v *
          Twisted.tAntipode (Twisted.tSingle g 1 * Twisted.tB) +
        Twisted.eMinus * Twisted.tSingle g 1 * Twisted.ePlus * v *
          Twisted.tAntipode (Twisted.tB * Twisted.tSingle g 1) +
        Twisted.eMinus * Twisted.tSingle g 1 * Twisted.eMinus * v *
          Twisted.tAntipode (Twisted.tB * Twisted.tSingle g 1 * Twisted.tB) ∈ _
      simp only [Twisted.tAntipode_mul, Twisted.tAntipode_tB, Twisted.tAntipode_single]
      have hterm : ∀ (c₁ c₂ c₃ : Twisted G),
          c₁ ∈ ι.toAlgHom.range → c₂ ∈ ι.toAlgHom.range → c₃ ∈ ι.toAlgHom.range →
          c₁ * (Twisted.tSingle g 1 * c₂ * Twisted.tSingle g⁻¹ 1) * c₃ ∈ ι.toAlgHom.range :=
        fun c₁ c₂ c₃ h₁ h₂ h₃ =>
          Subalgebra.mul_mem _ (Subalgebra.mul_mem _ h₁ (hconj g c₂ h₂)) h₃
      refine Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.add_mem _ ?_ ?_) ?_) ?_
      · convert hterm Twisted.ePlus (Twisted.ePlus * v * Twisted.tU) Twisted.tU hmemP
          (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hmemP hv) hmemU) hmemU using 1
        simp only [mul_assoc]
      · convert hterm Twisted.ePlus (Twisted.eMinus * v * Twisted.tB * Twisted.tU) Twisted.tU
          hmemP (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hmemM hv) hmemB)
            hmemU) hmemU using 1
        simp only [mul_assoc]
      · convert hterm Twisted.eMinus (Twisted.ePlus * v * Twisted.tU) (Twisted.tU * Twisted.tB)
          hmemM (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hmemP hv) hmemU)
          (Subalgebra.mul_mem _ hmemU hmemB) using 1
        simp only [mul_assoc]
      · convert hterm Twisted.eMinus (Twisted.eMinus * v * Twisted.tB * Twisted.tU)
          (Twisted.tU * Twisted.tB) hmemM
          (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hmemM hv) hmemB) hmemU)
          (Subalgebra.mul_mem _ hmemU hmemB) using 1
        simp only [mul_assoc]
    have hR_basis : ∀ (g : G) (v : Twisted G), v ∈ ι.toAlgHom.range →
        rightAdjoint (Twisted G) (Twisted.tSingle g 1) v ∈ ι.toAlgHom.range := by
      intro g v hv
      change TensorProduct.lift _ (Twisted.tComul (Twisted.tSingle g 1)) ∈ _
      rw [Twisted.tComul_single_expand]
      simp only [map_add, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      change Twisted.tAntipode (Twisted.ePlus * Twisted.tSingle g 1 * Twisted.ePlus) * v *
          Twisted.tSingle g 1 +
        Twisted.tAntipode (Twisted.ePlus * Twisted.tSingle g 1 * Twisted.eMinus) * v *
          (Twisted.tSingle g 1 * Twisted.tB) +
        Twisted.tAntipode (Twisted.eMinus * Twisted.tSingle g 1 * Twisted.ePlus) * v *
          (Twisted.tB * Twisted.tSingle g 1) +
        Twisted.tAntipode (Twisted.eMinus * Twisted.tSingle g 1 * Twisted.eMinus) * v *
          (Twisted.tB * Twisted.tSingle g 1 * Twisted.tB) ∈ _
      simp only [Twisted.tAntipode_mul, Twisted.tAntipode_ePlus, Twisted.tAntipode_eMinus,
        Twisted.tAntipode_single]
      have hterm : ∀ (c₁ c₂ c₃ : Twisted G),
          c₁ ∈ ι.toAlgHom.range → c₂ ∈ ι.toAlgHom.range → c₃ ∈ ι.toAlgHom.range →
          c₁ * (Twisted.tSingle g⁻¹ 1 * c₂ * Twisted.tSingle g 1) * c₃ ∈ ι.toAlgHom.range := by
        intro c₁ c₂ c₃ h₁ h₂ h₃
        have hc := hconj g⁻¹ c₂ h₂
        rw [inv_inv] at hc
        exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ h₁ hc) h₃
      refine Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.add_mem _ ?_ ?_) ?_) ?_
      · convert hterm (Twisted.ePlus * Twisted.tU) (Twisted.tU * Twisted.ePlus * v) 1
          (Subalgebra.mul_mem _ hmemP hmemU)
          (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hmemU hmemP) hv)
          (Subalgebra.one_mem _) using 1
        simp only [mul_one, mul_assoc]
      · convert hterm (Twisted.eMinus * Twisted.tU) (Twisted.tU * Twisted.ePlus * v) Twisted.tB
          (Subalgebra.mul_mem _ hmemM hmemU)
          (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hmemU hmemP) hv) hmemB using 1
        simp only [mul_assoc]
      · convert hterm (Twisted.ePlus * Twisted.tU)
          (Twisted.tU * Twisted.eMinus * v * Twisted.tB) 1
          (Subalgebra.mul_mem _ hmemP hmemU)
          (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hmemU hmemM) hv) hmemB)
          (Subalgebra.one_mem _) using 1
        simp only [mul_one, mul_assoc]
      · convert hterm (Twisted.eMinus * Twisted.tU)
          (Twisted.tU * Twisted.eMinus * v * Twisted.tB) Twisted.tB
          (Subalgebra.mul_mem _ hmemM hmemU)
          (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hmemU hmemM) hv) hmemB)
          hmemB using 1
        simp only [mul_assoc]
    intro h v hv
    have hhs : h = ∑ g ∈ (Twisted.tCoeff h).support, Twisted.tCoeff h g • Twisted.tSingle g 1 := by
      conv_lhs => rw [← Twisted.sum_tSingle h]
      exact Finset.sum_congr rfl (fun g _ => by rw [Twisted.smul_tSingle, mul_one])
    rw [hhs]
    constructor
    · refine Finset.induction_on (Twisted.tCoeff h).support (by simp [leftAdjoint])
        (fun g s hgs ih => ?_)
      rw [Finset.sum_insert hgs]
      have hadd : leftAdjoint (Twisted G) (Twisted.tCoeff h g • Twisted.tSingle g 1 +
          ∑ x ∈ s, Twisted.tCoeff h x • Twisted.tSingle x 1) v =
          Twisted.tCoeff h g • leftAdjoint (Twisted G) (Twisted.tSingle g 1) v +
            leftAdjoint (Twisted G) (∑ x ∈ s, Twisted.tCoeff h x • Twisted.tSingle x 1) v := by
        simp [leftAdjoint, map_add, map_smul]
      rw [hadd]
      exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ (hL_basis g v hv) _) ih
    · refine Finset.induction_on (Twisted.tCoeff h).support (by simp [rightAdjoint])
        (fun g s hgs ih => ?_)
      rw [Finset.sum_insert hgs]
      have hadd : rightAdjoint (Twisted G) (Twisted.tCoeff h g • Twisted.tSingle g 1 +
          ∑ x ∈ s, Twisted.tCoeff h x • Twisted.tSingle x 1) v =
          Twisted.tCoeff h g • rightAdjoint (Twisted G) (Twisted.tSingle g 1) v +
            rightAdjoint (Twisted G) (∑ x ∈ s, Twisted.tCoeff h x • Twisted.tSingle x 1) v := by
        simp [rightAdjoint, map_add, map_smul]
      rw [hadd]
      exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ (hR_basis g v hv) _) ih
  · exact ker_quotient_eq_augIdeal G.F1 ι.toAlgHom.range hrange

/-! ### Part 3: Proof that `¬ IsUpperSemisolvable (Twisted G)` -/

section NotUpper

noncomputable def tauG (x : Twisted G) : ℂ := Twisted.tCoeff x 1

lemma tauG_sub (x y : Twisted G) : tauG (x - y) = tauG x - tauG y := rfl

noncomputable def starG (x : Twisted G) : Twisted G :=
  ∑ g : G, Twisted.tSingle g⁻¹ (star (Twisted.tCoeff x g))

lemma tCoeff_tSingle (g h : G) (c : ℂ) :
    Twisted.tCoeff (Twisted.tSingle g c) h = if g = h then c else 0 := by
  change (MonoidAlgebra.single g c).coeff h = if g = h then c else 0
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma tCoeff_add (x y : Twisted G) (g : G) :
    Twisted.tCoeff (x + y) g = Twisted.tCoeff x g + Twisted.tCoeff y g := rfl

lemma tCoeff_sub (x y : Twisted G) (g : G) :
    Twisted.tCoeff (x - y) g = Twisted.tCoeff x g - Twisted.tCoeff y g := rfl

lemma tCoeff_smul (c : ℂ) (x : Twisted G) (g : G) :
    Twisted.tCoeff (c • x) g = c * Twisted.tCoeff x g := rfl

lemma tCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → Twisted G) (g : G) :
    Twisted.tCoeff (∑ i ∈ s, f i) g = ∑ i ∈ s, Twisted.tCoeff (f i) g := by
  classical
  refine Finset.induction_on s rfl (fun a t hat ih => ?_)
  rw [Finset.sum_insert hat, Finset.sum_insert hat, tCoeff_add, ih]

lemma tCoeff_one (g : G) :
    Twisted.tCoeff (1 : Twisted G) g = if (1 : G) = g then 1 else 0 :=
  tCoeff_tSingle 1 g 1

lemma tCoeff_ext {x y : Twisted G} (h : ∀ g : G, Twisted.tCoeff x g = Twisted.tCoeff y g) :
    x = y := by
  apply Twisted.toMA.injective
  exact MonoidAlgebra.ext (Finsupp.ext h)

lemma tCoeff_mul (x y : Twisted G) (g : G) :
    Twisted.tCoeff (x * y) g = ∑ h : G, Twisted.tCoeff x h * Twisted.tCoeff y (h⁻¹ * g) := by
  have hx : x = ∑ h : G, Twisted.tSingle h (Twisted.tCoeff x h) := by
    apply tCoeff_ext; intro k
    rw [tCoeff_sum]
    simp [tCoeff_tSingle]
  have hy : y = ∑ k : G, Twisted.tSingle k (Twisted.tCoeff y k) := by
    apply tCoeff_ext; intro k
    rw [tCoeff_sum]
    simp [tCoeff_tSingle]
  conv_lhs => rw [hx, hy]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Twisted.tSingle_mul, tCoeff_sum, tCoeff_tSingle]
  apply Finset.sum_congr rfl
  intro h _
  have huniq : (∑ k : G, if h * k = g then Twisted.tCoeff x h * Twisted.tCoeff y k else 0) =
      ∑ k : G, if k = h⁻¹ * g then Twisted.tCoeff x h * Twisted.tCoeff y k else 0 := by
    apply Finset.sum_congr rfl; intro k _
    have : (h * k = g) ↔ (k = h⁻¹ * g) := ⟨fun e => by rw [← e, inv_mul_cancel_left],
      fun e => by rw [e, mul_inv_cancel_left]⟩
    simp [this]
  rw [huniq]
  simp

lemma tCoeff_starG (x : Twisted G) (g : G) :
    Twisted.tCoeff (starG x) g = star (Twisted.tCoeff x g⁻¹) := by
  rw [starG, tCoeff_sum]
  simp_rw [tCoeff_tSingle]
  have : (∑ h : G, if h⁻¹ = g then star (Twisted.tCoeff x h) else 0) =
      ∑ h : G, if h = g⁻¹ then star (Twisted.tCoeff x h) else 0 := by
    apply Finset.sum_congr rfl; intro h _
    have : (h⁻¹ = g) ↔ (h = g⁻¹) := ⟨fun e => by rw [← e, inv_inv], fun e => by rw [e, inv_inv]⟩
    simp [this]
  rw [this]; simp

lemma starG_starG (x : Twisted G) : starG (starG x) = x := by
  apply tCoeff_ext; intro g
  rw [tCoeff_starG, tCoeff_starG, inv_inv, star_star]

lemma starG_one : starG 1 = 1 := by
  apply tCoeff_ext; intro g
  rw [tCoeff_starG, tCoeff_one, tCoeff_one]
  by_cases hg : g = 1
  · subst hg; simp
  · have hgi : g⁻¹ ≠ 1 := fun h => hg (inv_eq_one.mp h)
    simp [Ne.symm hg, Ne.symm hgi]

lemma starG_sub (x y : Twisted G) : starG (x - y) = starG x - starG y := by
  apply tCoeff_ext; intro g
  rw [tCoeff_starG, tCoeff_sub, tCoeff_sub, tCoeff_starG, tCoeff_starG, star_sub]

lemma starG_mul (x y : Twisted G) : starG (x * y) = starG y * starG x := by
  apply tCoeff_ext; intro g
  rw [tCoeff_starG, tCoeff_mul, tCoeff_mul, star_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_
  intro h
  have hmulL : (Equiv.mulLeft g) h = g * h := rfl
  rw [hmulL, tCoeff_starG, tCoeff_starG, star_mul']
  have h1 : (g * h)⁻¹ = h⁻¹ * g⁻¹ := mul_inv_rev g h
  have h2 : ((g * h)⁻¹ * g)⁻¹ = h := by
    rw [mul_inv_rev, inv_inv, inv_mul_cancel_left]
  rw [h2, h1, mul_comm]

lemma tauG_mul_comm (x y : Twisted G) : tauG (x * y) = tauG (y * x) := by
  simp only [tauG, tCoeff_mul, mul_one]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ ?_
  intro h
  simp [mul_comm]

lemma tauG_starG_mul (x y : Twisted G) :
    tauG (starG x * y) = ∑ g : G, star (Twisted.tCoeff x g) * Twisted.tCoeff y g := by
  simp only [tauG, tCoeff_mul, mul_one, tCoeff_starG]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ ?_
  intro g; simp

private lemma finsum_eq_zero_of_nonneg {α : Type} [Fintype α] {f : α → ℝ}
    (hnn : ∀ a, 0 ≤ f a) (hsum : ∑ a : α, f a = 0) (a : α) : f a = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnn k)).mp hsum a (Finset.mem_univ a)

lemma eq_zero_of_tauG_starG_mul_self {x : Twisted G} (h : tauG (starG x * x) = 0) : x = 0 := by
  rw [tauG_starG_mul] at h
  have hre : ∑ g : G, Complex.normSq (Twisted.tCoeff x g) = 0 := by
    have h1 := congrArg Complex.re h
    simp only [Complex.zero_re, Complex.re_sum] at h1
    convert h1 using 1
    apply Finset.sum_congr rfl; intro g _
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hall : ∀ g : G, Complex.normSq (Twisted.tCoeff x g) = 0 :=
    finsum_eq_zero_of_nonneg (fun k => Complex.normSq_nonneg _) hre
  apply tCoeff_ext; intro g
  exact Complex.normSq_eq_zero.mp (hall g)

private noncomputable def toEucG : Twisted G ≃ₗ[ℂ] EuclideanSpace ℂ G where
  toFun x := WithLp.toLp 2 (fun g => Twisted.tCoeff x g)
  invFun v := ∑ g : G, Twisted.tSingle g (v.ofLp g)
  map_add' _ _ := by ext g; rfl
  map_smul' _ _ := by ext g; rfl
  left_inv x := by
    dsimp only
    apply tCoeff_ext; intro g; rw [tCoeff_sum]; simp [tCoeff_tSingle]
  right_inv v := by
    dsimp only
    ext g
    have hof : ∀ f : G → ℂ, (WithLp.toLp 2 f).ofLp g = f g := fun _ => rfl
    rw [hof, tCoeff_sum]; simp [tCoeff_tSingle]

/-- Construct the central self-adjoint idempotent `e` from any two-sided ideal `I`. -/
lemma exists_central_idempotent_of_twoSided (I : Ideal (Twisted G))
    (hright : ∀ w ∈ I, ∀ r : Twisted G, w * r ∈ I) :
    ∃ e : Twisted G,
      (1 - e) ∈ I ∧
      (∀ x : Twisted G, x * e = e * x) ∧
      e * e = e ∧
      starG e = e ∧
      (∀ x : Twisted G, x ∈ I ↔ x * e = 0) := by
  have hinner : ∀ x y : Twisted G, inner ℂ (toEucG x) (toEucG y) = tauG (starG x * y) := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, tauG_starG_mul]
    change ∑ g : G, Twisted.tCoeff y g * star (Twisted.tCoeff x g) = _
    apply Finset.sum_congr rfl; intro g _; exact mul_comm _ _
  let S : Submodule ℂ (EuclideanSpace ℂ G) := (I.restrictScalars ℂ).map toEucG.toLinearMap
  obtain ⟨u, huS, v, hvS, huv⟩ := Submodule.exists_add_mem_mem_orthogonal (K := S) (toEucG 1)
  obtain ⟨f, hf_eq⟩ : ∃ f : Twisted G, f = toEucG.symm u := ⟨_, rfl⟩
  obtain ⟨e, he_eq⟩ : ∃ e : Twisted G, e = toEucG.symm v := ⟨_, rfl⟩
  have huf : toEucG f = u := by rw [hf_eq, toEucG.apply_symm_apply]
  have hve : toEucG e = v := by rw [he_eq, toEucG.apply_symm_apply]
  have hf_mem : f ∈ I := by
    rcases huS with ⟨w, hwI, hwu⟩
    have : f = w := toEucG.injective (huf.trans hwu.symm)
    rwa [this]
  have hfe : f + e = 1 := by
    apply toEucG.injective
    rw [map_add, huf, hve]
    exact huv.symm
  have h1e : 1 - e = f := by
    calc (1 : Twisted G) - e = (f + e) - e := by rw [hfe]
      _ = f := add_sub_cancel_right f e
  have hperp : ∀ w ∈ I, tauG (starG w * e) = 0 := by
    intro w hwI
    have hwS : toEucG w ∈ S := ⟨w, hwI, rfl⟩
    have h0 : inner ℂ (toEucG w) v = 0 := (Submodule.mem_orthogonal S v).mp hvS (toEucG w) hwS
    rw [← hve, hinner] at h0
    exact h0
  have hperp_mul_left : ∀ (x : Twisted G), ∀ w ∈ I, tauG (starG w * (x * e)) = 0 := by
    intro x w hwI
    have h1 : starG w * (x * e) = starG (starG x * w) * e := by
      rw [starG_mul, starG_starG, mul_assoc]
    rw [h1]
    exact hperp (starG x * w) (I.mul_mem_left (starG x) hwI)
  have hperp_mul_right : ∀ (x : Twisted G), ∀ w ∈ I, tauG (starG w * (e * x)) = 0 := by
    intro x w hwI
    have h1 : tauG (starG w * (e * x)) = tauG (starG (w * starG x) * e) := by
      rw [starG_mul, starG_starG, ← mul_assoc, tauG_mul_comm, ← mul_assoc]
    rw [h1]
    exact hperp (w * starG x) (hright w hwI (starG x))
  have hcent : ∀ x : Twisted G, x * e = e * x := by
    intro x
    have hdiff_I : x * e - e * x ∈ I := by
      have : x * e - e * x = f * x - x * f := by
        have h1 : x * (f + e) = x := by rw [hfe, mul_one]
        have h2 : (f + e) * x = x := by rw [hfe, one_mul]
        rw [mul_add] at h1; rw [add_mul] at h2
        have h3 : x * f + x * e = f * x + e * x := h1.trans h2.symm
        exact eq_sub_of_add_eq (by
          calc x * e - e * x + x * f = x * f + x * e - e * x := by abel
            _ = f * x + e * x - e * x := by rw [h3]
            _ = f * x := by abel)
      rw [this]
      exact I.sub_mem (hright f hf_mem x) (I.mul_mem_left x hf_mem)
    have h0 : tauG (starG (x * e - e * x) * (x * e - e * x)) = 0 := by
      rw [mul_sub, tauG_sub, hperp_mul_left x _ hdiff_I, hperp_mul_right x _ hdiff_I, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_tauG_starG_mul_self h0)
  have hidem : e * e = e := by
    have hef_I : e * f ∈ I := I.mul_mem_left e hf_mem
    have h0 : tauG (starG (e * f) * (e * f)) = 0 := hperp_mul_right f (e * f) hef_I
    have hef0 : e * f = 0 := eq_zero_of_tauG_starG_mul_self h0
    have h1 : e * (f + e) = e := by rw [hfe, mul_one]
    rw [mul_add, hef0, zero_add] at h1
    exact h1
  have hstar : starG e = e := by
    let y : Twisted G := starG e * (1 - e)
    have hy0 : starG y * y = 0 := by
      have h1 : starG y = starG (1 - e) * e := by
        simp only [y, starG_mul, starG_starG]
      rw [h1]
      calc starG (1 - e) * e * (starG e * (1 - e))
          = starG (1 - e) * (e * starG e) * (1 - e) := by simp only [mul_assoc]
        _ = starG (1 - e) * (starG e * e) * (1 - e) := by rw [hcent (starG e)]
        _ = starG (1 - e) * starG e * (e * (1 - e)) := by simp only [mul_assoc]
        _ = 0 := by rw [mul_sub, mul_one, hidem, sub_self, mul_zero]
    have hyz : y = 0 := eq_zero_of_tauG_starG_mul_self (by rw [hy0]; rfl)
    have hse : starG e * e = starG e := by
      have : starG e - starG e * e = 0 := by simpa [y, mul_sub, mul_one] using hyz
      exact (sub_eq_zero.mp this).symm
    have he : starG e * e = e := by
      have := congrArg starG hse
      rw [starG_mul, starG_starG] at this
      exact this
    exact hse.symm.trans he
  refine ⟨e, h1e ▸ hf_mem, hcent, hidem, hstar, ?_⟩
  intro x
  constructor
  · intro hxI
    have hxe_I : x * e ∈ I := hright x hxI e
    exact eq_zero_of_tauG_starG_mul_self (hperp_mul_left x (x * e) hxe_I)
  · intro hxe0
    have : x = x * f := by
      have h1 : x * (f + e) = x := by rw [hfe, mul_one]
      rw [mul_add, hxe0, add_zero] at h1
      exact h1.symm
    rw [this]
    exact I.mul_mem_left x hf_mem

/-- The six-line Cauchy–Schwarz lemma: every central self-adjoint idempotent `e` with `ε(e) = 1`
and `Δ_J(e) (e ⊗ e) = e ⊗ e` is the normalized sum `e_M` over a normal subgroup `M ◁ G`. -/
lemma idempotent_eq_normal_subgroup_avg (e : Twisted G)
    (hcent : ∀ x : Twisted G, x * e = e * x)
    (hidem : e * e = e)
    (hstar : starG e = e)
    (hcounit : Twisted.tCounit e = 1)
    (hne1 : e ≠ 1)
    (hcomul : Twisted.tComul e * (e ⊗ₜ[ℂ] e) = e ⊗ₜ[ℂ] e) :
    ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧
      (∀ g : G, g ∈ M ↔ Twisted.tSingle g 1 * e = e) ∧
      (∀ g ∈ M, Twisted.tCoeff e g = (Nat.card M : ℂ)⁻¹) ∧
      (∀ g ∉ M, Twisted.tCoeff e g = 0) := by
  classical
  let delta0 : Twisted G →ₗ[ℂ] Twisted G ⊗[ℂ] Twisted G :=
    Twisted.liftLin (fun g : G => Twisted.tSingle g 1 ⊗ₜ[ℂ] Twisted.tSingle g 1)
  have hcomul_eq : ∀ x : Twisted G, Twisted.tComul x = Twisted.tJ * delta0 x * Twisted.tJ := by
    have heq : Twisted.tComul =
        (LinearMap.mul ℂ (Twisted G ⊗[ℂ] Twisted G) Twisted.tJ).comp
          (((LinearMap.mul ℂ (Twisted G ⊗[ℂ] Twisted G)).flip Twisted.tJ).comp delta0) := by
      apply Twisted.linearMap_ext; intro g
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply', delta0,
        Twisted.liftLin_tSingle, one_smul, Twisted.tComul_single, mul_assoc]
    intro x
    have := LinearMap.congr_fun heq x
    simpa only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply', mul_assoc]
      using this
  have hJcomm : Twisted.tJ * (e ⊗ₜ[ℂ] e) = (e ⊗ₜ[ℂ] e) * Twisted.tJ := by
    rw [Twisted.tJ, add_mul, mul_add]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hcent]
  have hd0 : delta0 e * (e ⊗ₜ[ℂ] e) = e ⊗ₜ[ℂ] e := by
    calc delta0 e * (e ⊗ₜ[ℂ] e)
        = (Twisted.tJ * Twisted.tJ) * (delta0 e * (e ⊗ₜ[ℂ] e)) * (Twisted.tJ * Twisted.tJ) := by
          rw [Twisted.tJ_sq, one_mul, mul_one]
      _ = Twisted.tJ * (Twisted.tJ * delta0 e * ((e ⊗ₜ[ℂ] e) * Twisted.tJ)) * Twisted.tJ := by
          simp only [mul_assoc]
      _ = Twisted.tJ * (Twisted.tJ * delta0 e * (Twisted.tJ * (e ⊗ₜ[ℂ] e))) * Twisted.tJ := by
          rw [hJcomm]
      _ = Twisted.tJ * ((Twisted.tJ * delta0 e * Twisted.tJ) * (e ⊗ₜ[ℂ] e)) * Twisted.tJ := by
          simp only [mul_assoc]
      _ = Twisted.tJ * (Twisted.tComul e * (e ⊗ₜ[ℂ] e)) * Twisted.tJ := by rw [hcomul_eq]
      _ = Twisted.tJ * (e ⊗ₜ[ℂ] e) * Twisted.tJ := by rw [hcomul]
      _ = (e ⊗ₜ[ℂ] e) * (Twisted.tJ * Twisted.tJ) := by rw [hJcomm, mul_assoc]
      _ = e ⊗ₜ[ℂ] e := by rw [Twisted.tJ_sq, mul_one]
  -- Define coordinate functional tau2 : x ⊗ₜ y ↦ tauG x * tauG y
  let tau2 : Twisted G ⊗[ℂ] Twisted G →ₗ[ℂ] ℂ :=
    TensorProduct.lift (LinearMap.mk₂ ℂ (fun x y => tauG x * tauG y)
      (fun a₁ a₂ b => add_mul _ _ _) (fun c a b => smul_mul_assoc _ _ _)
      (fun a b₁ b₂ => mul_add _ _ _) (fun c a b => mul_smul_comm _ _ _))
  have hstar_coeff : ∀ g : G, Twisted.tCoeff e g⁻¹ = star (Twisted.tCoeff e g) := by
    intro g
    have := congrArg (fun u => Twisted.tCoeff u g⁻¹) hstar
    rw [tCoeff_starG, inv_inv] at this
    exact this.symm
  -- Equation (1): coeff of 1 in e * e = e gives ∑ k, normSq(c k) = c 1
  have heq1 : (∑ k : G, (Complex.normSq (Twisted.tCoeff e k) : ℂ)) = Twisted.tCoeff e 1 := by
    have h1 := congrArg (fun u => Twisted.tCoeff u 1) hidem
    rw [tCoeff_mul] at h1
    simp only [mul_one] at h1
    rw [← h1]
    apply Finset.sum_congr rfl; intro k _
    rw [hstar_coeff k, Complex.star_def, Complex.mul_conj]
  have hc1_re : (Twisted.tCoeff e 1).re = ∑ k : G, Complex.normSq (Twisted.tCoeff e k) := by
    have := congrArg Complex.re heq1
    simpa [Complex.re_sum] using this.symm
  have hc1_im : (Twisted.tCoeff e 1).im = 0 := by
    have := congrArg Complex.im heq1
    simpa [Complex.im_sum] using this.symm
  -- Equation (2): apply tau2 to delta0 e * (e ⊗ₜ e) = e ⊗ₜ e
  have heq2 : (∑ k : G, (Complex.normSq (Twisted.tCoeff e k) : ℂ) * star (Twisted.tCoeff e k)) =
      Twisted.tCoeff e 1 * Twisted.tCoeff e 1 := by
    have h2 := congrArg tau2 hd0
    have hRHS : tau2 (e ⊗ₜ[ℂ] e) = Twisted.tCoeff e 1 * Twisted.tCoeff e 1 := rfl
    have he_sum : e = ∑ k : G, Twisted.tSingle k (Twisted.tCoeff e k) := by
      apply tCoeff_ext; intro g; rw [tCoeff_sum]; simp [tCoeff_tSingle]
    have hLHS : tau2 (delta0 e * (e ⊗ₜ[ℂ] e)) =
        ∑ k : G, (Complex.normSq (Twisted.tCoeff e k) : ℂ) * star (Twisted.tCoeff e k) := by
      have hd_sum : delta0 e = ∑ k : G, delta0 (Twisted.tSingle k (Twisted.tCoeff e k)) := by
        rw [← map_sum, ← he_sum]
      rw [hd_sum, Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl; intro k _
      have hdk : delta0 (Twisted.tSingle k (Twisted.tCoeff e k)) =
          Twisted.tCoeff e k • (Twisted.tSingle k 1 ⊗ₜ[ℂ] Twisted.tSingle k 1) :=
        Twisted.liftLin_tSingle _ k (Twisted.tCoeff e k)
      rw [hdk, smul_mul_assoc, map_smul, Algebra.TensorProduct.tmul_mul_tmul]
      have htau2_tmul : tau2 ((Twisted.tSingle k 1 * e) ⊗ₜ[ℂ] (Twisted.tSingle k 1 * e)) =
          tauG (Twisted.tSingle k 1 * e) * tauG (Twisted.tSingle k 1 * e) := rfl
      rw [htau2_tmul, smul_eq_mul]
      have htk : tauG (Twisted.tSingle k 1 * e) = Twisted.tCoeff e k⁻¹ := by
        simp only [tauG, tCoeff_mul, mul_one, tCoeff_tSingle]
        simp
      rw [htk, hstar_coeff k, ← mul_assoc, Complex.star_def, Complex.mul_conj]
    rw [← hLHS, h2, hRHS]
  -- Nonnegativity: 2 * ((c 1).re - (c g).re) = ∑ h, normSq(c (g⁻¹ * h) - c h)
  have hdiff_nonneg : ∀ g : G,
      2 * ((Twisted.tCoeff e 1).re - (Twisted.tCoeff e g).re) =
        ∑ h : G, Complex.normSq (Twisted.tCoeff e (g⁻¹ * h) - Twisted.tCoeff e h) := by
    intro g
    have hsum_shift : ∑ h : G, Complex.normSq (Twisted.tCoeff e (g⁻¹ * h)) =
        (Twisted.tCoeff e 1).re := by
      rw [hc1_re]
      refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun _ => rfl)
    have hcross : (∑ h : G, star (Twisted.tCoeff e (g⁻¹ * h)) * Twisted.tCoeff e h) =
        Twisted.tCoeff e g := by
      have h1 := congrArg (fun u => Twisted.tCoeff u g) hidem
      rw [tCoeff_mul] at h1
      rw [← h1]
      refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft g)) _ _ ?_
      intro h
      have heq : ((Equiv.inv G).trans (Equiv.mulLeft g)) h = g * h⁻¹ := rfl
      rw [heq, ← hstar_coeff]
      have h1' : (g⁻¹ * h)⁻¹ = h⁻¹ * g := by rw [mul_inv_rev, inv_inv]
      have h2' : (g * h⁻¹)⁻¹ * g = h := by
        rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      rw [h1', h2']
      have hcomm_e : Twisted.tCoeff e (h⁻¹ * g) = Twisted.tCoeff e (g * h⁻¹) := by
        have hc2 : Twisted.tSingle h (1 : ℂ) * e = e * Twisted.tSingle h 1 := hcent _
        have hcg2 := congrArg (fun u => Twisted.tCoeff u g) hc2
        simp only [tCoeff_mul, tCoeff_tSingle] at hcg2
        have hL2 : (∑ k : G, (if h = k then (1 : ℂ) else 0) * Twisted.tCoeff e (k⁻¹ * g)) =
            Twisted.tCoeff e (h⁻¹ * g) := by simp
        have hR2 : (∑ k : G, Twisted.tCoeff e k * if h = k⁻¹ * g then 1 else 0) =
            Twisted.tCoeff e (g * h⁻¹) := by
          have : ∀ k : G, (h = k⁻¹ * g) ↔ (k = g * h⁻¹) := fun k =>
            ⟨fun e => by
              have := congrArg (fun u => k * u * h⁻¹) e
              simpa [mul_assoc] using this,
             fun e => by rw [e, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]⟩
          simp [this]
        exact (hL2.symm.trans hcg2).trans hR2
      rw [hcomm_e]
    have hexp : ∀ a b : ℂ, Complex.normSq (a - b) =
        Complex.normSq a + Complex.normSq b - 2 * (star a * b).re := by
      intro a b
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.star_def,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Complex.re_sum, hsum_shift, ← hc1_re, hcross]
    ring
  -- Subtract real part of eq2 from c1.re * eq1
  have hzero_sum : ∑ k : G,
      Complex.normSq (Twisted.tCoeff e k) * ((Twisted.tCoeff e 1).re - (Twisted.tCoeff e k).re) =
      0 := by
    have hre2 : ∑ k : G, Complex.normSq (Twisted.tCoeff e k) * (Twisted.tCoeff e k).re =
        (Twisted.tCoeff e 1).re * (Twisted.tCoeff e 1).re := by
      have h := congrArg Complex.re heq2
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.star_def, Complex.conj_re, hc1_im, mul_zero] at h
      exact h
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hc1_re, hre2, sub_self]
  have hnn_term : ∀ g : G,
      0 ≤ Complex.normSq (Twisted.tCoeff e g) *
        ((Twisted.tCoeff e 1).re - (Twisted.tCoeff e g).re) := fun g => by
    apply mul_nonneg (Complex.normSq_nonneg _)
    have h : 0 ≤ 2 * ((Twisted.tCoeff e 1).re - (Twisted.tCoeff e g).re) := by
      rw [hdiff_nonneg g]
      exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
    linarith
  have hterm_zero : ∀ k : G,
      Complex.normSq (Twisted.tCoeff e k) * ((Twisted.tCoeff e 1).re - (Twisted.tCoeff e k).re) =
      0 :=
    finsum_eq_zero_of_nonneg hnn_term hzero_sum
  -- Define normal subgroup M = {g : G | tSingle g 1 * e = e}
  let M : Subgroup G :=
    { carrier := {g : G | Twisted.tSingle g 1 * e = e}
      one_mem' := by change 1 * e = e; rw [one_mul]
      mul_mem' := fun {g₁ g₂} h₁ h₂ => by
        change Twisted.tSingle (g₁ * g₂) 1 * e = e
        rw [← Twisted.tSingle_mul_one, mul_assoc, h₂, h₁]
      inv_mem' := fun {g} hg => by
        change Twisted.tSingle g⁻¹ 1 * e = e
        calc Twisted.tSingle g⁻¹ 1 * e = Twisted.tSingle g⁻¹ 1 * (Twisted.tSingle g 1 * e) := by
              rw [hg]
          _ = (Twisted.tSingle g⁻¹ 1 * Twisted.tSingle g 1) * e := by rw [mul_assoc]
          _ = e := by rw [Twisted.tSingle_mul_one, inv_mul_cancel, Twisted.tSingle_one_eq_one,
              one_mul] }
  have hMnorm : M.Normal :=
    { conj_mem := fun g hg h => by
        change Twisted.tSingle (h * g * h⁻¹) 1 * e = e
        calc Twisted.tSingle (h * g * h⁻¹) 1 * e
            = Twisted.tSingle h 1 * (Twisted.tSingle g 1 * (Twisted.tSingle h⁻¹ 1 * e)) := by
              rw [← Twisted.tSingle_mul_one, ← Twisted.tSingle_mul_one]; simp only [mul_assoc]
          _ = Twisted.tSingle h 1 * (Twisted.tSingle g 1 * (e * Twisted.tSingle h⁻¹ 1)) := by
              rw [hcent]
          _ = Twisted.tSingle h 1 * ((Twisted.tSingle g 1 * e) * Twisted.tSingle h⁻¹ 1) := by
              simp only [mul_assoc]
          _ = Twisted.tSingle h 1 * (e * Twisted.tSingle h⁻¹ 1) := by rw [hg]
          _ = Twisted.tSingle h 1 * (Twisted.tSingle h⁻¹ 1 * e) := by rw [hcent]
          _ = e := by rw [← mul_assoc, Twisted.tSingle_mul_one, mul_inv_cancel,
              Twisted.tSingle_one_eq_one, one_mul] }
  have hcoeff_M : ∀ g : G, Twisted.tCoeff e g = if g ∈ M then Twisted.tCoeff e 1 else 0 := by
    intro g
    by_cases hg : g ∈ M
    · simp only [hg, ↓reduceIte]
      have hge : Twisted.tSingle g⁻¹ 1 * e = e := M.inv_mem hg
      have := congrArg (fun u => Twisted.tCoeff u 1) hge
      simp only [tCoeff_mul, tCoeff_tSingle, mul_one] at this
      simpa using this
    · simp only [hg, ↓reduceIte]
      rcases mul_eq_zero.mp (hterm_zero g) with h0 | h1
      · exact Complex.normSq_eq_zero.mp h0
      · exfalso; apply hg
        have hsum0 : ∑ h : G, Complex.normSq (Twisted.tCoeff e (g⁻¹ * h) - Twisted.tCoeff e h) =
            0 := by rw [← hdiff_nonneg g, h1, mul_zero]
        have hall : ∀ h : G, Twisted.tCoeff e (g⁻¹ * h) = Twisted.tCoeff e h := fun h =>
          sub_eq_zero.mp (Complex.normSq_eq_zero.mp
            (finsum_eq_zero_of_nonneg (fun _ => Complex.normSq_nonneg _) hsum0 h))
        change Twisted.tSingle g 1 * e = e
        apply tCoeff_ext; intro h
        simp only [tCoeff_mul, tCoeff_tSingle]
        simpa using hall h
  have hc1_val : Twisted.tCoeff e 1 = (Nat.card M : ℂ)⁻¹ := by
    have he_sum : e = ∑ g : G, Twisted.tSingle g (Twisted.tCoeff e g) := by
      apply tCoeff_ext; intro k; rw [tCoeff_sum]; simp [tCoeff_tSingle]
    have hcard : (Finset.univ.filter (· ∈ M)).card = Nat.card M := by
      rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
    have hmul : (Nat.card M : ℂ) * Twisted.tCoeff e 1 = 1 := by
      have : ∑ g : G, (if g ∈ M then Twisted.tCoeff e 1 else 0) =
          (Nat.card M : ℂ) * Twisted.tCoeff e 1 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
      have hc' : (1 : ℂ) = ∑ g : G, (if g ∈ M then Twisted.tCoeff e 1 else 0) := by
        have h1 : (1 : ℂ) = ∑ g : G, Twisted.tCoeff e g := by
          conv_lhs => rw [← hcounit]
          conv_lhs => rw [he_sum]
          rw [map_sum]
          exact Finset.sum_congr rfl (fun g _ => Twisted.tCounit_single g _)
        rw [h1]; exact Finset.sum_congr rfl (fun g _ => hcoeff_M g)
      rw [← this, ← hc']
    exact eq_inv_of_mul_eq_one_right hmul
  have hMne : M ≠ ⊥ := by
    intro hbot
    apply hne1
    apply tCoeff_ext; intro g
    rw [hcoeff_M, hc1_val, tCoeff_one]
    have hcard1 : Nat.card M = 1 := by
      rw [hbot, Nat.card_eq_fintype_card]; exact Fintype.card_unique
    rw [hcard1, Nat.cast_one, inv_one]
    by_cases hg : g = 1
    · subst hg; simp [M.one_mem]
    · have hnm : g ∉ M := by rw [hbot]; exact hg
      simp [hnm, Ne.symm hg]
  refine ⟨M, hMnorm, hMne, fun _ => Iff.rfl,
    fun g hg => by rw [hcoeff_M, if_pos hg, hc1_val],
    fun g hg => by rw [hcoeff_M, if_neg hg]⟩

/-- Core obstruction: `Twisted G` admits NO surjective non-injective `BialgHom` whose right
coinvariants form a trivial Hopf subalgebra. -/
lemma no_trivial_coinv_subalgebra
    (K : Type) [Ring K] [HopfAlgebra ℂ K]
    (Q : Type) [Ring Q] [HopfAlgebra ℂ Q]
    (ι : BialgHom ℂ K (Twisted G)) (π : BialgHom ℂ (Twisted G) Q)
    (_hι : Function.Injective ι)
    (hπ : Function.Surjective π)
    (hninj : ¬ Function.Injective π)
    (hcoinv : ι.toAlgHom.range.toSubmodule = rightCoinv (Twisted G) Q π)
    (htriv : IsTrivialHopf K) : False := by
  let I : Ideal (Twisted G) := RingHom.ker π.toAlgHom
  have hright : ∀ w ∈ I, ∀ r : Twisted G, w * r ∈ I := by
    intro w hw r
    simp only [I, RingHom.mem_ker] at hw ⊢
    rw [map_mul, hw, zero_mul]
  obtain ⟨e, h1eI, hcent, hidem, hstar, hI_iff⟩ := exists_central_idempotent_of_twoSided I hright
  have hπe : π e = 1 := by
    have h0 : π (1 - e) = 0 := h1eI
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0.symm
  have hcounit_e : Twisted.tCounit e = 1 := by
    have h := LinearMap.congr_fun π.counit_comp e
    simp only [LinearMap.comp_apply] at h
    change Coalgebra.counit (R := ℂ) (π e) = Twisted.tCounit e at h
    rw [hπe, Bialgebra.counit_one] at h
    exact h.symm
  have hne1 : e ≠ 1 := by
    intro he1
    apply hninj
    intro x₁ x₂ hx
    have hsub : x₁ - x₂ ∈ I := by
      change π.toAlgHom (x₁ - x₂) = 0
      rw [map_sub, sub_eq_zero]; exact hx
    have h0 := (hI_iff (x₁ - x₂)).mp hsub
    rw [he1, mul_one] at h0
    exact sub_eq_zero.mp h0
  -- Define section algebra map ρ : Q →ₗ[ℂ] Twisted G sending π x ↦ x * e
  have hρ_wd : ∀ x₁ x₂ : Twisted G, π x₁ = π x₂ → x₁ * e = x₂ * e := by
    intro x₁ x₂ hx
    have hsub : x₁ - x₂ ∈ I := by
      change π.toAlgHom (x₁ - x₂) = 0; rw [map_sub, sub_eq_zero]; exact hx
    have h0 := (hI_iff (x₁ - x₂)).mp hsub
    rw [sub_mul] at h0
    exact sub_eq_zero.mp h0
  let ρFun : Q → Twisted G := fun q => (hπ q).choose * e
  have hρπ : ∀ x : Twisted G, ρFun (π x) = x * e := fun x =>
    hρ_wd _ x (hπ (π x)).choose_spec
  let ρ : Q →ₗ[ℂ] Twisted G :=
    { toFun := ρFun
      map_add' := fun q₁ q₂ => by
        obtain ⟨x₁, rfl⟩ := hπ q₁; obtain ⟨x₂, rfl⟩ := hπ q₂
        rw [← map_add, hρπ, hρπ, hρπ, add_mul]
      map_smul' := fun c q => by
        obtain ⟨x, rfl⟩ := hπ q
        rw [← map_smul, hρπ, hρπ, smul_mul_assoc]; rfl }
  have hρ_one : ρ 1 = e := by
    rw [← map_one π]; change ρFun (π 1) = e; rw [hρπ, one_mul]
  have hρ_comp_l : ∀ t : Twisted G ⊗[ℂ] Twisted G,
      TensorProduct.map (LinearMap.id : Twisted G →ₗ[ℂ] Twisted G) ρ
        (LinearMap.lTensor (Twisted G) π.toAlgHom.toLinearMap t) = t * (1 ⊗ₜ[ℂ] e) := by
    intro t
    refine TensorProduct.induction_on t (by simp) (fun u v => ?_) (fun s r hs hr => by
      simp [map_add, add_mul, hs, hr])
    simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    change u ⊗ₜ[ℂ] ρFun (π v) = u ⊗ₜ[ℂ] (v * e)
    rw [hρπ]
  have hρ_comp_r : ∀ t : Twisted G ⊗[ℂ] Twisted G,
      TensorProduct.map ρ (LinearMap.id : Twisted G →ₗ[ℂ] Twisted G)
        (LinearMap.rTensor (Twisted G) π.toAlgHom.toLinearMap t) = t * (e ⊗ₜ[ℂ] 1) := by
    intro t
    refine TensorProduct.induction_on t (by simp) (fun u v => ?_) (fun s r hs hr => by
      simp [map_add, add_mul, hs, hr])
    simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    change ρFun (π u) ⊗ₜ[ℂ] v = (u * e) ⊗ₜ[ℂ] v
    rw [hρπ]
  have hρ_comp_both : ∀ t : Twisted G ⊗[ℂ] Twisted G,
      TensorProduct.map ρ ρ
        (TensorProduct.map π.toAlgHom.toLinearMap π.toAlgHom.toLinearMap t) = t * (e ⊗ₜ[ℂ] e) := by
    intro t
    refine TensorProduct.induction_on t (by simp) (fun u v => ?_) (fun s r hs hr => by
      simp [map_add, add_mul, hs, hr])
    simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
      Algebra.TensorProduct.tmul_mul_tmul]
    change ρFun (π u) ⊗ₜ[ℂ] ρFun (π v) = (u * e) ⊗ₜ[ℂ] (v * e)
    rw [hρπ, hρπ]
  -- Deduce Δ_J(e) * (e ⊗ e) = e ⊗ e
  have hcomul_e : Twisted.tComul e * (e ⊗ₜ[ℂ] e) = e ⊗ₜ[ℂ] e := by
    have h1 := LinearMap.congr_fun π.map_comp_comul e
    simp only [LinearMap.comp_apply] at h1
    change TensorProduct.map π.toAlgHom.toLinearMap π.toAlgHom.toLinearMap (Twisted.tComul e) =
      Coalgebra.comul (R := ℂ) (π e) at h1
    rw [hπe, Bialgebra.comul_one] at h1
    have h2 := congrArg (TensorProduct.map ρ ρ) h1
    rw [hρ_comp_both] at h2
    change Twisted.tComul e * (e ⊗ₜ[ℂ] e) = ρ 1 ⊗ₜ[ℂ] ρ 1 at h2
    rwa [hρ_one] at h2
  obtain ⟨M, hMnorm, hMne, hM_iff, he_in, he_out⟩ :=
    idempotent_eq_normal_subgroup_avg e hcent hidem hstar hcounit_e hne1 hcomul_e
  have : M.Normal := hMnorm
  have htA : (Twisted.tA : Twisted G) = Twisted.tSingle G.a 1 := rfl
  have htB : (Twisted.tB : Twisted G) = Twisted.tSingle G.b 1 := rfl
  -- Helper: π (tSingle g 1) = 1 iff g ∈ M
  have hπ_mem : ∀ g ∈ M, π (Twisted.tSingle g 1) = 1 := by
    intro g hg
    have hge : Twisted.tSingle g 1 * e = e := (hM_iff g).mp hg
    have hsub : (Twisted.tSingle g 1 - 1) * e = 0 := by rw [sub_mul, one_mul, hge, sub_self]
    have hmem : Twisted.tSingle g 1 - 1 ∈ I := (hI_iff _).mpr hsub
    have h0 : π (Twisted.tSingle g 1 - 1) = 0 := hmem
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0
  -- Key inclusion: every x ∈ rightCoinv also satisfies Δ_J(x) * (e ⊗ 1) = e ⊗ x!
  have hR_to_L : ∀ x : Twisted G, x ∈ rightCoinv (Twisted G) Q π →
      Twisted.tComul x * (e ⊗ₜ[ℂ] 1) = e ⊗ₜ[ℂ] x := by
    intro x hxR
    have hx_range : x ∈ ι.toAlgHom.range.toSubmodule := hcoinv.symm ▸ hxR
    rcases hx_range with ⟨k, rfl⟩
    -- First show π (ι k) = ε_K(k) • 1_Q for EVERY k ∈ K!
    have hπι : ∀ k' : K, π (ι k') = Coalgebra.counit (R := ℂ) k' • (1 : Q) := by
      intro k'
      have hkR : ι k' ∈ rightCoinv (Twisted G) Q π := by
        rw [← hcoinv]; exact ⟨k', rfl⟩
      have hker := LinearMap.mem_ker.mp hkR
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply, sub_eq_zero] at hker
      -- Apply (counit_H ⊗ id_Q) to (id ⊗ π)(Δ(ι k')) = ι k' ⊗ 1_Q
      have h3 := congrArg (LinearMap.rTensor Q (Coalgebra.counit (R := ℂ))) hker
      have hL : LinearMap.rTensor Q (Coalgebra.counit (R := ℂ))
          (LinearMap.lTensor (Twisted G) π.toAlgHom.toLinearMap
            (Coalgebra.comul (R := ℂ) (ι k'))) = (1 : ℂ) ⊗ₜ[ℂ] π (ι k') := by
        have hswap : ∀ t : Twisted G ⊗[ℂ] Twisted G,
            LinearMap.rTensor Q (Coalgebra.counit (R := ℂ))
              (LinearMap.lTensor (Twisted G) π.toAlgHom.toLinearMap t) =
            LinearMap.lTensor ℂ π.toAlgHom.toLinearMap
              (LinearMap.rTensor (Twisted G) (Coalgebra.counit (R := ℂ)) t) := by
          intro t
          refine TensorProduct.induction_on t (by simp) (fun a b => rfl) (fun u v hu hv => by
            simp [map_add, hu, hv])
        rw [hswap]
        have hrc := LinearMap.congr_fun
          (Coalgebra.rTensor_counit_comp_comul (R := ℂ) (A := Twisted G)) (ι k')
        simp only [LinearMap.comp_apply, TensorProduct.mk_apply] at hrc
        rw [hrc]; rfl
      have hR : LinearMap.rTensor Q (Coalgebra.counit (R := ℂ)) (ι k' ⊗ₜ[ℂ] (1 : Q)) =
          (1 : ℂ) ⊗ₜ[ℂ] (Coalgebra.counit (R := ℂ) k' • (1 : Q)) := by
        simp only [LinearMap.rTensor_tmul]
        have hc := LinearMap.congr_fun ι.counit_comp k'
        simp only [LinearMap.comp_apply] at hc
        change Coalgebra.counit (R := ℂ) (ι k') = Coalgebra.counit (R := ℂ) k' at hc
        rw [hc]
        calc Coalgebra.counit (R := ℂ) k' ⊗ₜ[ℂ] (1 : Q)
            = (Coalgebra.counit (R := ℂ) k' • (1 : ℂ)) ⊗ₜ[ℂ] (1 : Q) := by
              rw [smul_eq_mul, mul_one]
          _ = (1 : ℂ) ⊗ₜ[ℂ] (Coalgebra.counit (R := ℂ) k' • (1 : Q)) :=
              TensorProduct.smul_tmul _ _ _
      rw [hL, hR] at h3
      have h4 := congrArg (TensorProduct.lid ℂ Q) h3
      simpa using h4
    -- Now compute (π ⊗ id)(Δ(ι k)) = ((π ∘ ι) ⊗ ι)(Δ_K(k)) = 1_Q ⊗ ι k!
    have hcomp : LinearMap.rTensor (Twisted G) π.toAlgHom.toLinearMap
        (Coalgebra.comul (R := ℂ) (ι k)) = (1 : Q) ⊗ₜ[ℂ] ι k := by
      have hd := LinearMap.congr_fun ι.map_comp_comul k
      simp only [LinearMap.comp_apply] at hd
      change TensorProduct.map ι.toAlgHom.toLinearMap ι.toAlgHom.toLinearMap
          (Coalgebra.comul (R := ℂ) k) = Coalgebra.comul (R := ℂ) (ι k) at hd
      rw [← hd]
      have hfac : ∀ t : K ⊗[ℂ] K,
          LinearMap.rTensor (Twisted G) π.toAlgHom.toLinearMap
            (TensorProduct.map ι.toAlgHom.toLinearMap ι.toAlgHom.toLinearMap t) =
          TensorProduct.map (Algebra.linearMap ℂ Q) ι.toAlgHom.toLinearMap
            (LinearMap.rTensor K (Coalgebra.counit (R := ℂ)) t) := by
        intro t
        refine TensorProduct.induction_on t (by simp) (fun a b => ?_) (fun u v hu hv => by
          simp [map_add, hu, hv])
        simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
          Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
        change π (ι a) ⊗ₜ[ℂ] ι b = (Coalgebra.counit (R := ℂ) a • (1 : Q)) ⊗ₜ[ℂ] ι b
        rw [hπι a]
      rw [hfac]
      have hrc := LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := ℂ) (A := K)) k
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply] at hrc
      rw [hrc]
      simp only [TensorProduct.map_tmul, Algebra.linearMap_apply, map_one, AlgHom.toLinearMap_apply]
      rfl
    have hres := congrArg (TensorProduct.map ρ (LinearMap.id : Twisted G →ₗ[ℂ] Twisted G)) hcomp
    rw [hρ_comp_r] at hres
    change Twisted.tComul (ι.toAlgHom k) * (e ⊗ₜ[ℂ] 1) = ρ 1 ⊗ₜ[ℂ] ι.toAlgHom k at hres
    rwa [hρ_one] at hres
  -- Coordinate evaluation functional coord g₁ g₂ (u ⊗ₜ v) = tCoeff u g₁ * tCoeff v g₂
  let coord : G → G → Twisted G ⊗[ℂ] Twisted G →ₗ[ℂ] ℂ := fun g₁ g₂ =>
    TensorProduct.lift (LinearMap.mk₂ ℂ (fun u v => Twisted.tCoeff u g₁ * Twisted.tCoeff v g₂)
      (fun a₁ a₂ b => add_mul _ _ _) (fun c a b => smul_mul_assoc _ _ _)
      (fun a b₁ b₂ => mul_add _ _ _) (fun c a b => mul_smul_comm _ _ _))
  have hcoord : ∀ g₁ g₂ u v, coord g₁ g₂ (u ⊗ₜ[ℂ] v) =
      Twisted.tCoeff u g₁ * Twisted.tCoeff v g₂ := fun _ _ _ _ => rfl
  have hcard_ne : ((Nat.card M : ℂ)⁻¹) ≠ 0 := by
    have hpos : 0 < Nat.card M := Nat.card_pos_iff.mpr ⟨⟨⟨1, M.one_mem⟩⟩, inferInstance⟩
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hpos.ne')
  -- Now split into our 3 cases!
  by_cases haM : G.a ∈ M
  · have hyM : G.y ∈ M := G.mem_y_of_mem_a haM
    by_cases hbM : G.b ∈ M
    · -- CASE 1: a ∈ M and b ∈ M -> every m ∈ M has tSingle m 1 ∈ rightCoinv
      have hzM : G.z ∈ M := G.mem_z_of_nontrivial hMne
      have hmemR : ∀ m ∈ M, Twisted.tSingle m 1 ∈ rightCoinv (Twisted G) Q π := by
        intro m hm
        rw [rightCoinv, LinearMap.mem_ker]
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply,
          TensorProduct.mk_apply, sub_eq_zero]
        change LinearMap.lTensor (Twisted G) π.toAlgHom.toLinearMap
          (Twisted.tComul (Twisted.tSingle m 1)) = Twisted.tSingle m 1 ⊗ₜ[ℂ] 1
        rw [Twisted.tComul_single_expand]
        simp only [map_add, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_mul]
        change (Twisted.ePlus * Twisted.tSingle m 1 * Twisted.ePlus) ⊗ₜ[ℂ] π (Twisted.tSingle m 1) +
          (Twisted.ePlus * Twisted.tSingle m 1 * Twisted.eMinus) ⊗ₜ[ℂ]
            (π (Twisted.tSingle m 1) * π Twisted.tB) +
          (Twisted.eMinus * Twisted.tSingle m 1 * Twisted.ePlus) ⊗ₜ[ℂ]
            (π Twisted.tB * π (Twisted.tSingle m 1)) +
          (Twisted.eMinus * Twisted.tSingle m 1 * Twisted.eMinus) ⊗ₜ[ℂ]
            (π Twisted.tB * π (Twisted.tSingle m 1) * π Twisted.tB) = _
        have hπb : π Twisted.tB = 1 := hπ_mem G.b hbM
        rw [hπ_mem m hm, hπb, mul_one, mul_one, ← TensorProduct.add_tmul,
          ← TensorProduct.add_tmul, ← TensorProduct.add_tmul]
        refine congrArg (· ⊗ₜ[ℂ] (1 : Q)) ?_
        calc Twisted.ePlus * Twisted.tSingle m 1 * Twisted.ePlus +
              Twisted.ePlus * Twisted.tSingle m 1 * Twisted.eMinus +
              Twisted.eMinus * Twisted.tSingle m 1 * Twisted.ePlus +
              Twisted.eMinus * Twisted.tSingle m 1 * Twisted.eMinus
            = (Twisted.ePlus + Twisted.eMinus) * Twisted.tSingle m 1 *
                (Twisted.ePlus + Twisted.eMinus) := by simp only [add_mul, mul_add]; abel
          _ = Twisted.tSingle m 1 := by rw [Twisted.ePlus_add_eMinus, one_mul, mul_one]
      have ha_ran : Twisted.tSingle G.a 1 ∈ ι.toAlgHom.range := by
        change Twisted.tSingle G.a 1 ∈ ι.toAlgHom.range.toSubmodule
        rw [hcoinv]; exact hmemR G.a haM
      have hy_ran : Twisted.tSingle G.y 1 ∈ ι.toAlgHom.range := by
        change Twisted.tSingle G.y 1 ∈ ι.toAlgHom.range.toSubmodule
        rw [hcoinv]; exact hmemR G.y hyM
      have hz_ran : Twisted.tSingle G.z 1 ∈ ι.toAlgHom.range := by
        change Twisted.tSingle G.z 1 ∈ ι.toAlgHom.range.toSubmodule
        rw [hcoinv]; exact hmemR G.z hzM
      rcases htriv with hcomm | hcocomm
      · obtain ⟨ka, hka⟩ := ha_ran
        obtain ⟨ky, hky⟩ := hy_ran
        have heq : Twisted.tSingle G.a (1 : ℂ) * Twisted.tSingle G.y 1 =
            Twisted.tSingle G.y 1 * Twisted.tSingle G.a 1 := by
          rw [← hka, ← hky, ← map_mul, ← map_mul, hcomm ka ky]
        rw [Twisted.tSingle_mul_one, Twisted.tSingle_mul_one] at heq
        have h0 := congrArg (fun u => Twisted.tCoeff u (G.a * G.y)) heq
        rw [tCoeff_tSingle, tCoeff_tSingle] at h0
        simp only [↓reduceIte] at h0
        apply G.a_not_comm_y
        by_contra hne
        simp [Ne.symm hne] at h0
      · obtain ⟨kz, hkz⟩ := hz_ran
        have hcz : TensorProduct.comm ℂ (Twisted G) (Twisted G)
            (Twisted.tComul (Twisted.tSingle G.z 1)) =
            Twisted.tComul (Twisted.tSingle G.z 1) := by
          have hd := LinearMap.congr_fun ι.map_comp_comul kz
          simp only [LinearMap.comp_apply] at hd
          change TensorProduct.map ι.toAlgHom.toLinearMap ι.toAlgHom.toLinearMap
              (Coalgebra.comul (R := ℂ) kz) = Twisted.tComul (ι kz) at hd
          have hιz : ι kz = Twisted.tSingle G.z 1 := hkz
          rw [hιz] at hd
          rw [← hd]
          have hnat : ∀ t : K ⊗[ℂ] K,
              TensorProduct.comm ℂ (Twisted G) (Twisted G)
                (TensorProduct.map ι.toAlgHom.toLinearMap ι.toAlgHom.toLinearMap t) =
              TensorProduct.map ι.toAlgHom.toLinearMap ι.toAlgHom.toLinearMap
                (TensorProduct.comm ℂ K K t) := by
            intro t
            refine TensorProduct.induction_on t (by simp) (fun u v => rfl) (fun s r hs hr => by
              simp [map_add, hs, hr])
          rw [hnat]
          have hcc : TensorProduct.comm ℂ K K (Coalgebra.comul (R := ℂ) kz) =
              Coalgebra.comul (R := ℂ) kz :=
            LinearMap.congr_fun hcocomm.comm_comp_comul kz
          rw [hcc]
        -- Simplify tComul (tSingle z 1) using a * z = z * a
        have hcommP : Twisted.tSingle G.z (1 : ℂ) * Twisted.ePlus =
            Twisted.ePlus * Twisted.tSingle G.z 1 := by
          simp only [Twisted.ePlus, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one,
            one_mul]
          rw [Twisted.tSingle_mul_one, Twisted.tSingle_mul_one]
          change (1 / 2 : ℂ) • (Twisted.tSingle G.z 1 + Twisted.tSingle (G.z * G.a) 1) =
            (1 / 2 : ℂ) • (Twisted.tSingle G.z 1 + Twisted.tSingle (G.a * G.z) 1)
          rw [G.a_comm_z]
        have hcommM : Twisted.tSingle G.z (1 : ℂ) * Twisted.eMinus =
            Twisted.eMinus * Twisted.tSingle G.z 1 := by
          simp only [Twisted.eMinus, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one,
            one_mul]
          rw [Twisted.tSingle_mul_one, Twisted.tSingle_mul_one]
          change (1 / 2 : ℂ) • (Twisted.tSingle G.z 1 - Twisted.tSingle (G.z * G.a) 1) =
            (1 / 2 : ℂ) • (Twisted.tSingle G.z 1 - Twisted.tSingle (G.a * G.z) 1)
          rw [G.a_comm_z]
        have hDz : Twisted.tComul (Twisted.tSingle G.z 1) =
            (Twisted.ePlus * Twisted.tSingle G.z 1) ⊗ₜ[ℂ] Twisted.tSingle G.z 1 +
            (Twisted.eMinus * Twisted.tSingle G.z 1) ⊗ₜ[ℂ]
              Twisted.tSingle (G.b * G.z * G.b) 1 := by
          rw [Twisted.tComul_single_expand]
          have h1 : Twisted.ePlus * Twisted.tSingle G.z 1 * Twisted.ePlus =
              Twisted.ePlus * Twisted.tSingle G.z 1 := by
            rw [mul_assoc, hcommP, ← mul_assoc, Twisted.ePlus_sq]
          have h2 : Twisted.ePlus * Twisted.tSingle G.z 1 * Twisted.eMinus = 0 := by
            rw [mul_assoc, hcommM, ← mul_assoc, Twisted.ePlus_mul_eMinus, zero_mul]
          have h3 : Twisted.eMinus * Twisted.tSingle G.z 1 * Twisted.ePlus = 0 := by
            rw [mul_assoc, hcommP, ← mul_assoc, Twisted.eMinus_mul_ePlus, zero_mul]
          have h4 : Twisted.eMinus * Twisted.tSingle G.z 1 * Twisted.eMinus =
              Twisted.eMinus * Twisted.tSingle G.z 1 := by
            rw [mul_assoc, hcommM, ← mul_assoc, Twisted.eMinus_sq]
          rw [h1, h2, h3, h4]
          simp only [TensorProduct.zero_tmul, add_zero]
          rw [htB, Twisted.tSingle_mul_one, Twisted.tSingle_mul_one]
        rw [hDz] at hcz
        have heval := congrArg (coord G.z (G.b * G.z * G.b)) hcz
        have hne_z1 : G.b * G.z * G.b ≠ G.z := by decide
        have hne_z2 : G.a * G.z ≠ G.b * G.z * G.b := by decide
        have hne_z3 : G.a * G.z ≠ G.z := by decide
        have hPz : Twisted.tCoeff (Twisted.ePlus * Twisted.tSingle G.z 1) G.z = 1 / 2 := by
          simp only [Twisted.ePlus, smul_mul_assoc, add_mul, one_mul, Twisted.tSingle_mul_one,
            tCoeff_smul, tCoeff_add, tCoeff_tSingle]
          change (1 / 2 : ℂ) * ((if G.z = G.z then 1 else 0) +
            (if G.a * G.z = G.z then 1 else 0)) = 1 / 2
          simp [hne_z3]
        have hMz : Twisted.tCoeff (Twisted.eMinus * Twisted.tSingle G.z 1) G.z = 1 / 2 := by
          simp only [Twisted.eMinus, smul_mul_assoc, sub_mul, one_mul, Twisted.tSingle_mul_one,
            tCoeff_smul, tCoeff_sub, tCoeff_tSingle]
          change (1 / 2 : ℂ) * ((if G.z = G.z then 1 else 0) -
            (if G.a * G.z = G.z then 1 else 0)) = 1 / 2
          simp [hne_z3]
        have hMbzb : Twisted.tCoeff (Twisted.eMinus * Twisted.tSingle G.z 1)
            (G.b * G.z * G.b) = 0 := by
          simp only [Twisted.eMinus, smul_mul_assoc, sub_mul, one_mul, Twisted.tSingle_mul_one,
            tCoeff_smul, tCoeff_sub, tCoeff_tSingle]
          change (1 / 2 : ℂ) * ((if G.z = G.b * G.z * G.b then 1 else 0) -
            (if G.a * G.z = G.b * G.z * G.b then 1 else 0)) = 0
          simp [hne_z1.symm, hne_z2]
        have hPbzb : Twisted.tCoeff (Twisted.ePlus * Twisted.tSingle G.z 1)
            (G.b * G.z * G.b) = 0 := by
          simp only [Twisted.ePlus, smul_mul_assoc, add_mul, one_mul, Twisted.tSingle_mul_one,
            tCoeff_smul, tCoeff_add, tCoeff_tSingle]
          change (1 / 2 : ℂ) * ((if G.z = G.b * G.z * G.b then 1 else 0) +
            (if G.a * G.z = G.b * G.z * G.b then 1 else 0)) = 0
          simp [hne_z1.symm, hne_z2]
        simp only [map_add, TensorProduct.comm_tmul, hcoord, tCoeff_tSingle, hPz, hMz, hMbzb, hPbzb,
          hne_z1, hne_z1.symm, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add] at heval
        norm_num at heval
    · -- CASE 2: a ∈ M and b ∉ M -> x = b*y - b*(a*y*a⁻¹) ∈ rightCoinv \ leftCoinv!
      let y' : G := G.a * G.y * G.a⁻¹
      have hy'M : y' ∈ M := hMnorm.conj_mem G.y hyM G.a
      let x : Twisted G := Twisted.tSingle (G.b * G.y) 1 - Twisted.tSingle (G.b * y') 1
      have hax : Twisted.tA * x = -(x * Twisted.tA) := by
        simp only [x, htA, mul_sub, sub_mul, Twisted.tSingle_mul_one, neg_sub]
        have h1 : G.a * (G.b * G.y) = G.b * y' * G.a := by
          have : G.a * (G.b * G.y) = G.b * (G.a * G.y) := by rw [← mul_assoc, G.a_comm_b, mul_assoc]
          rw [this]; dsimp [y']; rw [mul_assoc, inv_mul_cancel_right]
        have h2 : G.a * (G.b * y') = G.b * G.y * G.a := by
          calc G.a * (G.b * y') = G.b * ((G.a * G.a) * G.y * G.a⁻¹) := by
                dsimp [y']
                rw [← mul_assoc G.a G.b, G.a_comm_b]; simp only [mul_assoc]
            _ = G.b * G.y * G.a := by rw [G.a_sq, one_mul, G.a_inv, mul_assoc]
        rw [h1, h2]
      have hxPP : Twisted.ePlus * x * Twisted.ePlus = 0 := by
        have h : x * Twisted.ePlus = Twisted.eMinus * x := by
          simp only [Twisted.ePlus, Twisted.eMinus, mul_smul_comm, smul_mul_assoc, mul_add, sub_mul,
            mul_one, one_mul]
          change (1 / 2 : ℂ) • (x + x * Twisted.tA) = (1 / 2 : ℂ) • (x - Twisted.tA * x)
          rw [hax, sub_neg_eq_add]
        rw [mul_assoc, h, ← mul_assoc, Twisted.ePlus_mul_eMinus, zero_mul]
      have hxMM : Twisted.eMinus * x * Twisted.eMinus = 0 := by
        have h : x * Twisted.eMinus = Twisted.ePlus * x := by
          simp only [Twisted.ePlus, Twisted.eMinus, mul_smul_comm, smul_mul_assoc, mul_sub, add_mul,
            mul_one, one_mul]
          change (1 / 2 : ℂ) • (x - x * Twisted.tA) = (1 / 2 : ℂ) • (x + Twisted.tA * x)
          rw [hax, ← sub_eq_add_neg]
        rw [mul_assoc, h, ← mul_assoc, Twisted.eMinus_mul_ePlus, zero_mul]
      have hxPM : Twisted.ePlus * x * Twisted.eMinus = Twisted.ePlus * x := by
        have h : x * Twisted.eMinus = Twisted.ePlus * x := by
          simp only [Twisted.ePlus, Twisted.eMinus, mul_smul_comm, smul_mul_assoc, mul_sub, add_mul,
            mul_one, one_mul]
          change (1 / 2 : ℂ) • (x - x * Twisted.tA) = (1 / 2 : ℂ) • (x + Twisted.tA * x)
          rw [hax, ← sub_eq_add_neg]
        rw [mul_assoc, h, ← mul_assoc, Twisted.ePlus_sq]
      have hxMP : Twisted.eMinus * x * Twisted.ePlus = Twisted.eMinus * x := by
        have h : x * Twisted.ePlus = Twisted.eMinus * x := by
          simp only [Twisted.ePlus, Twisted.eMinus, mul_smul_comm, smul_mul_assoc, mul_add, sub_mul,
            mul_one, one_mul]
          change (1 / 2 : ℂ) • (x + x * Twisted.tA) = (1 / 2 : ℂ) • (x - Twisted.tA * x)
          rw [hax, sub_neg_eq_add]
        rw [mul_assoc, h, ← mul_assoc, Twisted.eMinus_sq]
      -- Compute (id ⊗ π)(Δ_J x) = x ⊗ 1_Q using π(b*m*b) = 1_Q and π(b*b*m) = 1_Q!
      have hxR : x ∈ rightCoinv (Twisted G) Q π := by
        rw [rightCoinv, LinearMap.mem_ker]
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply,
          TensorProduct.mk_apply, sub_eq_zero]
        change LinearMap.lTensor (Twisted G) π.toAlgHom.toLinearMap (Twisted.tComul x) =
          x ⊗ₜ[ℂ] (1 : Q)
        have hπ_by : π (Twisted.tSingle (G.b * G.y) 1) = π Twisted.tB := by
          rw [← Twisted.tSingle_mul_one, map_mul, hπ_mem G.y hyM, mul_one]; rfl
        have hπ_by' : π (Twisted.tSingle (G.b * y') 1) = π Twisted.tB := by
          rw [← Twisted.tSingle_mul_one, map_mul, hπ_mem y' hy'M, mul_one]; rfl
        have hπB2 : π Twisted.tB * π Twisted.tB = 1 := by
          rw [← map_mul, Twisted.tB_sq, map_one]
        have hDx : LinearMap.lTensor (Twisted G) π.toAlgHom.toLinearMap (Twisted.tComul x) =
            (Twisted.ePlus * x * Twisted.ePlus) ⊗ₜ[ℂ] π Twisted.tB +
            (Twisted.ePlus * x * Twisted.eMinus) ⊗ₜ[ℂ] (1 : Q) +
            (Twisted.eMinus * x * Twisted.ePlus) ⊗ₜ[ℂ] (1 : Q) +
            (Twisted.eMinus * x * Twisted.eMinus) ⊗ₜ[ℂ] π Twisted.tB := by
          simp only [x, map_sub, Twisted.tComul_single_expand, map_add, LinearMap.lTensor_tmul,
            AlgHom.toLinearMap_apply, map_mul]
          change ((Twisted.ePlus * Twisted.tSingle (G.b * G.y) 1 * Twisted.ePlus) ⊗ₜ[ℂ]
              π (Twisted.tSingle (G.b * G.y) 1) +
            (Twisted.ePlus * Twisted.tSingle (G.b * G.y) 1 * Twisted.eMinus) ⊗ₜ[ℂ]
              (π (Twisted.tSingle (G.b * G.y) 1) * π Twisted.tB) +
            (Twisted.eMinus * Twisted.tSingle (G.b * G.y) 1 * Twisted.ePlus) ⊗ₜ[ℂ]
              (π Twisted.tB * π (Twisted.tSingle (G.b * G.y) 1)) +
            (Twisted.eMinus * Twisted.tSingle (G.b * G.y) 1 * Twisted.eMinus) ⊗ₜ[ℂ]
              (π Twisted.tB * π (Twisted.tSingle (G.b * G.y) 1) * π Twisted.tB)) -
           ((Twisted.ePlus * Twisted.tSingle (G.b * y') 1 * Twisted.ePlus) ⊗ₜ[ℂ]
              π (Twisted.tSingle (G.b * y') 1) +
            (Twisted.ePlus * Twisted.tSingle (G.b * y') 1 * Twisted.eMinus) ⊗ₜ[ℂ]
              (π (Twisted.tSingle (G.b * y') 1) * π Twisted.tB) +
            (Twisted.eMinus * Twisted.tSingle (G.b * y') 1 * Twisted.ePlus) ⊗ₜ[ℂ]
              (π Twisted.tB * π (Twisted.tSingle (G.b * y') 1)) +
            (Twisted.eMinus * Twisted.tSingle (G.b * y') 1 * Twisted.eMinus) ⊗ₜ[ℂ]
              (π Twisted.tB * π (Twisted.tSingle (G.b * y') 1) * π Twisted.tB)) = _
          rw [hπ_by, hπ_by', hπB2, one_mul]
          simp only [mul_sub, sub_mul, TensorProduct.sub_tmul]
          abel
        rw [hDx, hxPP, hxMM, hxPM, hxMP, TensorProduct.zero_tmul, zero_add, add_zero,
          ← TensorProduct.add_tmul, ← add_mul, Twisted.ePlus_add_eMinus, one_mul]
      have hxL := hR_to_L x hxR
      -- Evaluate coord 1 (G.b * G.y) on Twisted.tComul x * (e ⊗ₜ 1) = e ⊗ₜ x
      have heval := congrArg (coord 1 (G.b * G.y)) hxL
      have hPe : Twisted.ePlus * e = e := by
        simp only [Twisted.ePlus, smul_mul_assoc, add_mul, one_mul]
        change (1 / 2 : ℂ) • (e + Twisted.tSingle G.a 1 * e) = e
        rw [(hM_iff G.a).mp haM, ← two_smul ℂ e, smul_smul]; norm_num
      have hMe : Twisted.eMinus * e = 0 := by
        simp only [Twisted.eMinus, smul_mul_assoc, sub_mul, one_mul]
        change (1 / 2 : ℂ) • (e - Twisted.tSingle G.a 1 * e) = 0
        rw [(hM_iff G.a).mp haM, sub_self, smul_zero]
      -- Simplify LHS: every term of Twisted.tComul x * (e ⊗ₜ 1) has left factor
      -- (ePlus*g*ePlus)*e or (eMinus*g*ePlus)*e (since eMinus * e = 0), and g*e = b*e.
      have hge1 : Twisted.tSingle (G.b * G.y) 1 * e = Twisted.tB * e := by
        rw [← Twisted.tSingle_mul_one, mul_assoc, (hM_iff G.y).mp hyM]; rfl
      have hge2 : Twisted.tSingle (G.b * y') 1 * e = Twisted.tB * e := by
        rw [← Twisted.tSingle_mul_one, mul_assoc, (hM_iff y').mp hy'M]; rfl
      have hBe1 : Twisted.tCoeff (Twisted.tB * e) 1 = 0 := by
        rw [htB, tCoeff_mul]
        simp only [tCoeff_tSingle, mul_one]
        have : (∑ h : G, (if G.b = h then (1 : ℂ) else 0) * Twisted.tCoeff e h⁻¹) =
            Twisted.tCoeff e G.b := by
          simp [G.b_inv]
        rw [this, he_out G.b hbM]
      have hLHS_zero : coord 1 (G.b * G.y) (Twisted.tComul x * (e ⊗ₜ[ℂ] 1)) = 0 := by
        simp only [x, map_sub, sub_mul, Twisted.tComul_single_expand, add_mul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        have hkill : ∀ g : G, Twisted.tSingle g 1 * e = Twisted.tB * e →
            Twisted.ePlus * Twisted.tSingle g 1 * Twisted.ePlus * e = Twisted.tB * e ∧
            Twisted.ePlus * Twisted.tSingle g 1 * Twisted.eMinus * e = 0 ∧
            Twisted.eMinus * Twisted.tSingle g 1 * Twisted.ePlus * e = 0 ∧
            Twisted.eMinus * Twisted.tSingle g 1 * Twisted.eMinus * e = 0 := by
          intro g hge
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [mul_assoc (Twisted.ePlus * Twisted.tSingle g 1), hPe, mul_assoc, hge,
              ← mul_assoc, Twisted.ePlus_comm_tB, mul_assoc, hPe]
          · rw [mul_assoc (Twisted.ePlus * Twisted.tSingle g 1), hMe, mul_zero]
          · rw [mul_assoc (Twisted.eMinus * Twisted.tSingle g 1), hPe, mul_assoc, hge,
              ← mul_assoc, Twisted.eMinus_comm_tB, mul_assoc, hMe, mul_zero]
          · rw [mul_assoc (Twisted.eMinus * Twisted.tSingle g 1), hMe, mul_zero]
        obtain ⟨k1a, k1b, k1c, k1d⟩ := hkill (G.b * G.y) hge1
        obtain ⟨k2a, k2b, k2c, k2d⟩ := hkill (G.b * y') hge2
        rw [k1a, k1b, k1c, k1d, k2a, k2b, k2c, k2d]
        simp only [TensorProduct.zero_tmul, add_zero, hcoord, hBe1, zero_mul, sub_self]
      have hRHS_ne : coord 1 (G.b * G.y) (e ⊗ₜ[ℂ] x) = (Nat.card M : ℂ)⁻¹ := by
        rw [hcoord, he_in 1 M.one_mem]
        simp only [x, tCoeff_sub, tCoeff_tSingle]
        have hneq : G.b * y' ≠ G.b * G.y := by
          intro h
          have hyy : y' = G.y := mul_left_cancel h
          apply G.a_not_comm_y
          dsimp [y'] at hyy
          have := congrArg (· * G.a) hyy
          rwa [inv_mul_cancel_right] at this
        simp [hneq]
      rw [hLHS_zero, hRHS_ne] at heval
      exact hcard_ne heval.symm
  · -- CASE 3: a ∉ M -> b ∉ M, a*b ∉ M, z ∈ M, tSingle z 1 ∈ rightCoinv \ leftCoinv!
    have hzM : G.z ∈ M := G.mem_z_of_nontrivial hMne
    have hcommP : Twisted.tSingle G.z (1 : ℂ) * Twisted.ePlus =
        Twisted.ePlus * Twisted.tSingle G.z 1 := by
      simp only [Twisted.ePlus, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul]
      rw [Twisted.tSingle_mul_one, Twisted.tSingle_mul_one]
      change (1 / 2 : ℂ) • (Twisted.tSingle G.z 1 + Twisted.tSingle (G.z * G.a) 1) =
        (1 / 2 : ℂ) • (Twisted.tSingle G.z 1 + Twisted.tSingle (G.a * G.z) 1)
      rw [G.a_comm_z]
    have hcommM : Twisted.tSingle G.z (1 : ℂ) * Twisted.eMinus =
        Twisted.eMinus * Twisted.tSingle G.z 1 := by
      simp only [Twisted.eMinus, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul]
      rw [Twisted.tSingle_mul_one, Twisted.tSingle_mul_one]
      change (1 / 2 : ℂ) • (Twisted.tSingle G.z 1 - Twisted.tSingle (G.z * G.a) 1) =
        (1 / 2 : ℂ) • (Twisted.tSingle G.z 1 - Twisted.tSingle (G.a * G.z) 1)
      rw [G.a_comm_z]
    have hDz : Twisted.tComul (Twisted.tSingle G.z 1) =
        (Twisted.ePlus * Twisted.tSingle G.z 1) ⊗ₜ[ℂ] Twisted.tSingle G.z 1 +
        (Twisted.eMinus * Twisted.tSingle G.z 1) ⊗ₜ[ℂ] Twisted.tSingle (G.b * G.z * G.b) 1 := by
      rw [Twisted.tComul_single_expand]
      have h1 : Twisted.ePlus * Twisted.tSingle G.z 1 * Twisted.ePlus =
          Twisted.ePlus * Twisted.tSingle G.z 1 := by
        rw [mul_assoc, hcommP, ← mul_assoc, Twisted.ePlus_sq]
      have h2 : Twisted.ePlus * Twisted.tSingle G.z 1 * Twisted.eMinus = 0 := by
        rw [mul_assoc, hcommM, ← mul_assoc, Twisted.ePlus_mul_eMinus, zero_mul]
      have h3 : Twisted.eMinus * Twisted.tSingle G.z 1 * Twisted.ePlus = 0 := by
        rw [mul_assoc, hcommP, ← mul_assoc, Twisted.eMinus_mul_ePlus, zero_mul]
      have h4 : Twisted.eMinus * Twisted.tSingle G.z 1 * Twisted.eMinus =
          Twisted.eMinus * Twisted.tSingle G.z 1 := by
        rw [mul_assoc, hcommM, ← mul_assoc, Twisted.eMinus_sq]
      rw [h1, h2, h3, h4]
      simp only [TensorProduct.zero_tmul, add_zero]
      rw [htB, Twisted.tSingle_mul_one, Twisted.tSingle_mul_one]
    have hbzbM : G.b * G.z * G.b ∈ M := by
      have h := hMnorm.conj_mem G.z hzM G.b
      rwa [G.b_inv] at h
    have hzR : Twisted.tSingle G.z 1 ∈ rightCoinv (Twisted G) Q π := by
      rw [rightCoinv, LinearMap.mem_ker]
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply, sub_eq_zero]
      change LinearMap.lTensor (Twisted G) π.toAlgHom.toLinearMap
        (Twisted.tComul (Twisted.tSingle G.z 1)) = Twisted.tSingle G.z 1 ⊗ₜ[ℂ] (1 : Q)
      rw [hDz, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
      simp only [AlgHom.toLinearMap_apply]
      change (Twisted.ePlus * Twisted.tSingle G.z 1) ⊗ₜ[ℂ] π (Twisted.tSingle G.z 1) +
        (Twisted.eMinus * Twisted.tSingle G.z 1) ⊗ₜ[ℂ] π (Twisted.tSingle (G.b * G.z * G.b) 1) = _
      rw [hπ_mem G.z hzM, hπ_mem _ hbzbM, ← TensorProduct.add_tmul, ← add_mul,
        Twisted.ePlus_add_eMinus, one_mul]
    have hzL := hR_to_L (Twisted.tSingle G.z 1) hzR
    rw [hDz, add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, mul_one, mul_assoc, mul_assoc, (hM_iff G.z).mp hzM] at hzL
    have heval := congrArg (coord G.a G.z) hzL
    have hne_z : G.b * G.z * G.b ≠ G.z := by decide
    have hPe_a : Twisted.tCoeff (Twisted.ePlus * e) G.a = (1 / 2 : ℂ) * (Nat.card M : ℂ)⁻¹ := by
      simp only [Twisted.ePlus, smul_mul_assoc, add_mul, one_mul, tCoeff_smul, tCoeff_add,
        he_out G.a haM, zero_add]
      have h2 : Twisted.tCoeff (Twisted.tSingle G.a 1 * e) G.a = (Nat.card M : ℂ)⁻¹ := by
        rw [tCoeff_mul]
        simp only [tCoeff_tSingle]
        have : (∑ h : G, (if G.a = h then (1 : ℂ) else 0) * Twisted.tCoeff e (h⁻¹ * G.a)) =
            Twisted.tCoeff e 1 := by simp [inv_mul_cancel]
        rw [this, he_in 1 M.one_mem]
      change (1 / 2 : ℂ) * Twisted.tCoeff (Twisted.tSingle G.a 1 * e) G.a = _
      rw [h2]
    simp only [map_add, hcoord, tCoeff_tSingle, ↓reduceIte, hne_z, mul_one, mul_zero, add_zero,
      hPe_a, he_out G.a haM] at heval
    have hne0 : (1 / 2 : ℂ) * (Nat.card M : ℂ)⁻¹ ≠ 0 :=
      mul_ne_zero (by norm_num) hcard_ne
    exact hne0 heval

/-- Construct the inverse `BialgHom` of a bijective `BialgHom`. -/
noncomputable def invBialgHom {A B : Type} [Ring A] [HopfAlgebra ℂ A] [Ring B] [HopfAlgebra ℂ B]
    (φ : BialgHom ℂ A B) (hφ : Function.Bijective φ) : BialgHom ℂ B A :=
  let eAlg : A ≃ₐ[ℂ] B := AlgEquiv.ofBijective φ.toAlgHom hφ
  let hsym : ∀ u : A, eAlg.symm (φ u) = u := fun u => eAlg.symm_apply_apply u
  mkBialgHom eAlg.symm.toAlgHom
    (by
      apply LinearMap.ext; intro b
      obtain ⟨a, rfl⟩ := hφ.2 b
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom]
      rw [hsym a]
      have hc := LinearMap.congr_fun φ.counit_comp a
      simp only [LinearMap.comp_apply] at hc
      exact hc.symm)
    (by
      apply LinearMap.ext; intro b
      obtain ⟨a, rfl⟩ := hφ.2 b
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom]
      rw [hsym a]
      have hd := LinearMap.congr_fun φ.map_comp_comul a
      simp only [LinearMap.comp_apply] at hd
      change TensorProduct.map φ.toAlgHom.toLinearMap φ.toAlgHom.toLinearMap
          (Coalgebra.comul (R := ℂ) a) = Coalgebra.comul (R := ℂ) (φ a) at hd
      rw [← hd]
      have hcancel : ∀ t : A ⊗[ℂ] A,
          TensorProduct.map eAlg.symm.toAlgHom.toLinearMap eAlg.symm.toAlgHom.toLinearMap
            (TensorProduct.map φ.toAlgHom.toLinearMap φ.toAlgHom.toLinearMap t) = t := by
        intro t
        refine TensorProduct.induction_on t (by simp) (fun u v => ?_) (fun s r hs hr => by
          rw [map_add, map_add, hs, hr])
        simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom]
        change eAlg.symm (φ u) ⊗ₜ[ℂ] eAlg.symm (φ v) = u ⊗ₜ[ℂ] v
        rw [hsym u, hsym v]
      exact hcancel (Coalgebra.comul (R := ℂ) a))

lemma not_isUpperSemisolvable_of_bialgEquiv :
    ∀ (H' : Type) [Ring H'] [HopfAlgebra ℂ H'],
      IsUpperSemisolvable H' →
      ∀ (φ : BialgHom ℂ (Twisted G) H'), Function.Bijective φ → False := by
  intro H' _ _ hU
  induction hU with
  | base H' hdim =>
    intro φ hφ
    let eLin : Twisted G ≃ₗ[ℂ] H' := LinearEquiv.ofBijective φ.toAlgHom.toLinearMap hφ
    have hfin : Module.finrank ℂ (Twisted G) = 1 := eLin.finrank_eq.trans hdim
    -- Twisted G has linearly independent elements 1 and tSingle G.a 1, so finrank ≥ 2!
    have hcard : Module.finrank ℂ (Twisted G) = Fintype.card G := by
      let eF : Twisted G ≃ₗ[ℂ] (G → ℂ) :=
        { toFun := fun x g => Twisted.tCoeff x g
          invFun := fun f => ∑ g : G, Twisted.tSingle g (f g)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun x => by
            dsimp only; apply tCoeff_ext; intro g; rw [tCoeff_sum]; simp [tCoeff_tSingle]
          right_inv := fun f => by
            dsimp only; ext g; rw [tCoeff_sum]; simp [tCoeff_tSingle] }
      rw [eF.finrank_eq, Module.finrank_pi]
    have hge2 : 1 < Fintype.card G := Fintype.one_lt_card_iff.mpr ⟨1, G.a, by decide⟩
    omega
  | step H' K Q ι π hι hπ hcoinv _ htriv _ ih =>
    intro φ hφ
    by_cases hπinj : Function.Injective π
    · exact ih (π.comp φ) ⟨hπinj.comp hφ.1, hπ.comp hφ.2⟩
    · let φInv : BialgHom ℂ H' (Twisted G) := invBialgHom φ hφ
      have hφInv_φ : ∀ x : Twisted G, φInv (φ x) = x := fun x =>
        (AlgEquiv.ofBijective φ.toAlgHom hφ).symm_apply_apply x
      have hφ_φInv : ∀ y : H', φ (φInv y) = y := fun y =>
        (AlgEquiv.ofBijective φ.toAlgHom hφ).apply_symm_apply y
      let π' : BialgHom ℂ (Twisted G) Q := π.comp φ
      let ι' : BialgHom ℂ K (Twisted G) := φInv.comp ι
      have hι' : Function.Injective ι' := by
        intro k₁ k₂ hk
        apply hι
        have := congrArg φ hk
        change φ (φInv (ι k₁)) = φ (φInv (ι k₂)) at this
        rwa [hφ_φInv, hφ_φInv] at this
      have hπ' : Function.Surjective π' := hπ.comp hφ.2
      have hninj' : ¬ Function.Injective π' := by
        intro hinj
        apply hπinj
        intro y₁ y₂ hy
        obtain ⟨x₁, rfl⟩ := hφ.2 y₁
        obtain ⟨x₂, rfl⟩ := hφ.2 y₂
        exact congrArg φ (hinj hy)
      have hcoinv' : ι'.toAlgHom.range.toSubmodule = rightCoinv (Twisted G) Q π' := by
        ext x
        have hmem_iff : x ∈ rightCoinv (Twisted G) Q π' ↔ φ x ∈ rightCoinv H' Q π := by
          simp only [rightCoinv, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.flip_apply, TensorProduct.mk_apply, sub_eq_zero]
          have hd := LinearMap.congr_fun φ.map_comp_comul x
          simp only [LinearMap.comp_apply] at hd
          change TensorProduct.map φ.toAlgHom.toLinearMap φ.toAlgHom.toLinearMap
              (Coalgebra.comul (R := ℂ) x) = Coalgebra.comul (R := ℂ) (φ x) at hd
          have hpull : ∀ t : Twisted G ⊗[ℂ] Twisted G,
              LinearMap.lTensor H' π.toAlgHom.toLinearMap
                (TensorProduct.map φ.toAlgHom.toLinearMap φ.toAlgHom.toLinearMap t) =
              LinearMap.rTensor Q φ.toAlgHom.toLinearMap
                (LinearMap.lTensor (Twisted G) π'.toAlgHom.toLinearMap t) := by
            intro t
            refine TensorProduct.induction_on t (by simp) (fun u v => rfl) (fun s r hs hr => by
              simp [map_add, hs, hr])
          rw [← hd, hpull]
          constructor
          · intro h; rw [h]; rfl
          · intro h
            have hinv := congrArg (LinearMap.rTensor Q φInv.toAlgHom.toLinearMap) h
            have hcancel : ∀ t : Twisted G ⊗[ℂ] Q,
                LinearMap.rTensor Q φInv.toAlgHom.toLinearMap
                  (LinearMap.rTensor Q φ.toAlgHom.toLinearMap t) = t := by
              intro t
              refine TensorProduct.induction_on t (by simp) (fun u q => ?_) (fun s r hs hr => by
                simp [map_add, hs, hr])
              simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
              change φInv (φ u) ⊗ₜ[ℂ] q = u ⊗ₜ[ℂ] q
              rw [hφInv_φ]
            rw [hcancel] at hinv
            simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply] at hinv
            change LinearMap.lTensor (Twisted G) π'.toAlgHom.toLinearMap
              (Coalgebra.comul (R := ℂ) x) = φInv (φ x) ⊗ₜ[ℂ] (1 : Q) at hinv
            rwa [hφInv_φ] at hinv
        rw [hmem_iff, ← hcoinv]
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨k, (hφ_φInv (ι k)).symm⟩
        · rintro ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hk' : ι k = φ x := hk
          change φInv (ι k) = x
          rw [hk', hφInv_φ]
      exact no_trivial_coinv_subalgebra K Q ι' π' hι' hπ' hninj' hcoinv' htriv

lemma not_isUpperSemisolvable_twistedG : ¬ IsUpperSemisolvable (Twisted G) :=
  fun hU => not_isUpperSemisolvable_of_bialgEquiv (Twisted G) hU (BialgHom.id ℂ (Twisted G))
    Function.bijective_id

end NotUpper


end MO96788Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96788.main) := by
  intro hall
  have hiff := hall (MO96788Proof.Twisted MO96788Proof.G) inferInstance inferInstance
  exact MO96788Proof.not_isUpperSemisolvable_twistedG
    (hiff.mpr MO96788Proof.isLowerSemisolvable_twistedG)
