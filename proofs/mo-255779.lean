import OMAStatements.S_mo_255779
import Mathlib

open MulOpposite OMA.S_mo_255779

namespace OMA.P_mo_255779

universe u

section Corner

variable {A : Type*} [Ring A] {e : A}

lemma corner_left (he : IsIdempotentElem e) (c : he.Corner) : e * c.1 = c.1 :=
  ((Subsemigroup.mem_corner_iff he).mp c.2).1

lemma corner_right (he : IsIdempotentElem e) (c : he.Corner) : c.1 * e = c.1 :=
  ((Subsemigroup.mem_corner_iff he).mp c.2).2

/-- The corner element `e x e`. -/
def mkC (he : IsIdempotentElem e) (x : A) : he.Corner := ⟨e * x * e, x, rfl⟩

lemma mkC_val (he : IsIdempotentElem e) (x : A) : (mkC he x).1 = e * x * e := rfl

lemma mkC_add (he : IsIdempotentElem e) (x y : A) : mkC he (x + y) = mkC he x + mkC he y :=
  Subtype.ext (by simp only [mkC_val]; show e * (x + y) * e = e * x * e + e * y * e; noncomm_ring)

lemma mkC_e (he : IsIdempotentElem e) : mkC he e = 1 :=
  Subtype.ext (by simp only [mkC_val, he.eq]; rfl)

lemma one_val (he : IsIdempotentElem e) : (1 : he.Corner).1 = e := rfl

end Corner

/-! ## Essential surjectivity: the coinduced bimodule -/

section ES

variable {A : Type*} [Ring A] {e : A} (he : IsIdempotentElem e) (N : Type*) [AddCommGroup N]
  [Module he.Corner N] [Module he.Cornerᵐᵒᵖ N] [SMulCommClass he.Corner he.Cornerᵐᵒᵖ N]

/-- Bi-additive maps `h : A × A → N` with `h (c x) y = c h(x, y)` and `h x (y c) = h(x, y) c`. -/
def S : AddSubgroup (A →+ A →+ N) where
  carrier := {h | ∀ (c : he.Corner) (x y : A),
    h (c.1 * x) y = c • h x y ∧ h x (y * c.1) = op c • h x y}
  add_mem' := by
    intro h k hh hk c x y
    simp only [AddMonoidHom.add_apply, (hh c x y).1, (hk c x y).1, (hh c x y).2, (hk c x y).2,
      smul_add, and_self]
  zero_mem' := by intro c x y; simp
  neg_mem' := by
    intro h hh c x y
    simp only [AddMonoidHom.neg_apply, (hh c x y).1, (hh c x y).2, smul_neg, and_self]

abbrev Wt := ↥(S he N)

lemma S_left (h : Wt he N) (c : he.Corner) (x y : A) : h.1 (c.1 * x) y = c • h.1 x y :=
  (h.2 c x y).1

lemma S_right (h : Wt he N) (c : he.Corner) (x y : A) : h.1 x (y * c.1) = op c • h.1 x y :=
  (h.2 c x y).2

/-- left action: `(a • h) x y = h (x * a) y`. -/
def lact (a : A) (h : Wt he N) : Wt he N :=
  ⟨h.1.comp (AddMonoidHom.mulRight a), fun c x y => by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulRight, mul_assoc]
    exact ⟨S_left he N h c _ _, S_right he N h c _ _⟩⟩

/-- right action: `(op a • h) x y = h x (a * y)`. -/
def ract (a : A) (h : Wt he N) : Wt he N :=
  ⟨AddMonoidHom.mk' (fun x => (h.1 x).comp (AddMonoidHom.mulLeft a)) (by
      intro x y; ext z; simp), fun c x y => by
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft,
      ← mul_assoc]
    exact ⟨S_left he N h c _ _, S_right he N h c _ _⟩⟩

@[simp] lemma lact_apply (a : A) (h : Wt he N) (x y : A) :
    (lact he N a h).1 x y = h.1 (x * a) y := rfl

@[simp] lemma ract_apply (a : A) (h : Wt he N) (x y : A) :
    (ract he N a h).1 x y = h.1 x (a * y) := rfl

lemma Wt_ext {h k : Wt he N} (H : ∀ x y, h.1 x y = k.1 x y) : h = k :=
  Subtype.ext (AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => H x y)

instance instModA : Module A (Wt he N) where
  smul := lact he N
  one_smul h := Wt_ext he N (fun x y => by simp [HSMul.hSMul])
  mul_smul a b h := Wt_ext he N (fun x y => by
    show h.1 (x * (a * b)) y = h.1 (x * a * b) y
    rw [mul_assoc])
  smul_zero a := Wt_ext he N (fun x y => rfl)
  smul_add a h k := Wt_ext he N (fun x y => rfl)
  add_smul a b h := Wt_ext he N (fun x y => by
    show h.1 (x * (a + b)) y = h.1 (x * a) y + h.1 (x * b) y
    rw [mul_add, map_add, AddMonoidHom.add_apply])
  zero_smul h := Wt_ext he N (fun x y => by
    show h.1 (x * 0) y = 0
    rw [mul_zero, map_zero, AddMonoidHom.zero_apply])

instance instModAop : Module Aᵐᵒᵖ (Wt he N) where
  smul a := ract he N a.unop
  one_smul h := Wt_ext he N (fun x y => by
    show h.1 x (1 * y) = h.1 x y
    rw [one_mul])
  mul_smul a b h := Wt_ext he N (fun x y => by
    show h.1 x ((a * b).unop * y) = h.1 x (b.unop * (a.unop * y))
    rw [unop_mul, mul_assoc])
  smul_zero a := Wt_ext he N (fun x y => rfl)
  smul_add a h k := Wt_ext he N (fun x y => rfl)
  add_smul a b h := Wt_ext he N (fun x y => by
    show h.1 x ((a + b).unop * y) = h.1 x (a.unop * y) + h.1 x (b.unop * y)
    rw [unop_add, add_mul, map_add])
  zero_smul h := Wt_ext he N (fun x y => by
    show h.1 x ((0 : Aᵐᵒᵖ).unop * y) = 0
    rw [unop_zero, zero_mul, map_zero])

lemma smulA_apply (a : A) (h : Wt he N) (x y : A) : (a • h).1 x y = h.1 (x * a) y := rfl

lemma smulAop_apply (a : Aᵐᵒᵖ) (h : Wt he N) (x y : A) :
    (a • h).1 x y = h.1 x (a.unop * y) := rfl

instance instComm : SMulCommClass A Aᵐᵒᵖ (Wt he N) where
  smul_comm a b h := Wt_ext he N (fun x y => rfl)

/-- an element of the corner `eWe` is determined by its value at `(e, e)`. -/
lemma corner_formula (h : Wt he N) (hh : h ∈ cornerSub e (Wt he N)) (x y : A) :
    h.1 x y = mkC he x • op (mkC he y) • h.1 e e := by
  have h1 : ∀ x y, h.1 (x * e) y = h.1 x y := fun x y => by
    rw [← smulA_apply, hh.1]
  have h2 : ∀ x y, h.1 x (e * y) = h.1 x y := fun x y => by
    have := smulAop_apply he N (op e) h x y
    rw [hh.2] at this
    exact this.symm
  have h3 : ∀ x y, h.1 x (y * e) = h.1 x y := fun x y => by
    have := S_right he N h 1 x y
    rwa [one_val, op_one, one_smul] at this
  have h4 : ∀ x y, h.1 (e * x) y = h.1 x y := fun x y => by
    have := S_left he N h 1 x y
    rwa [one_val, one_smul] at this
  calc h.1 x y = h.1 (e * (x * e)) y := by rw [h4, h1]
    _ = h.1 ((mkC he x).1 * e) y := by rw [mkC_val, mul_assoc, mul_assoc, he.eq, ← mul_assoc]
    _ = mkC he x • h.1 e (e * y * e) := by rw [S_left, h3, h2]
    _ = mkC he x • h.1 e (e * (mkC he y).1) := by
      rw [mkC_val, ← mul_assoc, ← mul_assoc, he.eq]
    _ = _ := by rw [S_right]

lemma mkC_mul_left (c : he.Corner) (x : A) : mkC he (c.1 * x) = c * mkC he x := by
  apply Subtype.ext
  show e * (c.1 * x) * e = c.1 * (e * x * e)
  simp only [← mul_assoc, corner_left, corner_right]

lemma mkC_mul_right (c : he.Corner) (x : A) : mkC he (x * c.1) = mkC he x * c := by
  apply Subtype.ext
  show e * (x * c.1) * e = e * x * e * c.1
  simp only [mul_assoc, corner_left, corner_right]

lemma mkC_mul_e (x : A) : mkC he (x * e) = mkC he x := by
  apply Subtype.ext
  show e * (x * e) * e = e * x * e
  simp only [mul_assoc, he.eq]

lemma mkC_e_mul (x : A) : mkC he (e * x) = mkC he x := by
  apply Subtype.ext
  show e * (e * x) * e = e * x * e
  simp only [← mul_assoc, he.eq]

variable {N} in
/-- the element of `eWe` attached to `n : N`. -/
def hn (n : N) : Wt he N :=
  ⟨AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => mkC he x • op (mkC he y) • n) (by
      intro y z; rw [mkC_add, op_add, add_smul, smul_add])) (by
      intro x x'; ext y; simp only [mkC_add, add_smul, AddMonoidHom.mk'_apply,
        AddMonoidHom.add_apply]), fun c x y => by
    simp only [AddMonoidHom.mk'_apply]
    refine ⟨by rw [mkC_mul_left, mul_smul], ?_⟩
    rw [mkC_mul_right, op_mul, mul_smul, smul_comm]⟩

variable {N} in
lemma hn_apply (n : N) (x y : A) : (hn he n).1 x y = mkC he x • op (mkC he y) • n := rfl

variable {N} in
lemma hn_mem (n : N) : hn he n ∈ cornerSub e (Wt he N) := by
  refine ⟨Wt_ext he N fun x y => ?_, Wt_ext he N fun x y => ?_⟩
  · rw [smulA_apply, hn_apply, hn_apply, mkC_mul_e]
  · rw [smulAop_apply, hn_apply, hn_apply, unop_op, mkC_e_mul]

/-- `ψ : eWe ≃ N`, `h ↦ h(e, e)`. -/
def psi : cornerSub e (Wt he N) ≃+ N where
  toFun h := (h : Wt he N).1 e e
  invFun n := ⟨hn he n, hn_mem he n⟩
  left_inv h := Subtype.ext (Wt_ext he N fun x y => by
    rw [hn_apply, corner_formula he N h.1 h.2])
  right_inv n := by
    show mkC he e • op (mkC he e) • n = n
    rw [mkC_e, op_one, one_smul, one_smul]
  map_add' h k := rfl

lemma psi_left (c : he.Corner) (x y : cornerSub e (Wt he N))
    (hxy : (y : Wt he N) = c.1 • (x : Wt he N)) : psi he N y = c • psi he N x := by
  show (y : Wt he N).1 e e = c • (x : Wt he N).1 e e
  rw [hxy, smulA_apply, corner_left, ← corner_right he c, S_left]

lemma psi_right (c : he.Corner) (x y : cornerSub e (Wt he N))
    (hxy : (y : Wt he N) = op c.1 • (x : Wt he N)) : psi he N y = op c • psi he N x := by
  show (y : Wt he N).1 e e = op c • (x : Wt he N).1 e e
  rw [hxy, smulAop_apply, unop_op, corner_right, ← corner_left he c, S_right]

end ES

/-! ## Full faithfulness -/

section FF

variable {A : Type*} [Ring A] {e : A} (he : IsIdempotentElem e)
  {W W' : Type*} [AddCommGroup W] [Module A W] [Module Aᵐᵒᵖ W] [SMulCommClass A Aᵐᵒᵖ W]
  [AddCommGroup W'] [Module A W'] [Module Aᵐᵒᵖ W'] [SMulCommClass A Aᵐᵒᵖ W']

lemma nf (a b c d : A) (w : W) : a • op b • c • op d • w = (a * c) • op (d * b) • w := by
  rw [← smul_comm c (op b), smul_smul, smul_smul, op_mul]

include he in
lemma sand_mem (w : W) : e • op e • w ∈ cornerSub e W := by
  refine ⟨by rw [smul_smul, he.eq], ?_⟩
  show op e • e • op e • w = e • op e • w
  rw [← smul_comm e (op e), smul_smul (op e) (op e), ← op_mul, he.eq]

/-- `w ↦ e w e`. -/
def sand : W →+ cornerSub e W where
  toFun w := ⟨e • op e • w, sand_mem he w⟩
  map_zero' := Subtype.ext (by simp)
  map_add' v w := Subtype.ext (by simp [smul_add])

variable (φ : cornerSub e W →+ cornerSub e W')

/-- `w ↦ φ (e w e)`. -/
def Phi : W →+ W' := (cornerSub e W').subtype.comp (φ.comp (sand he))

lemma Phi_apply (w : W) : Phi he φ w = (φ ⟨e • op e • w, sand_mem he w⟩ : W') := rfl

lemma Phi_of_mem (x : cornerSub e W) : Phi he φ x = (φ x : W') := by
  rw [Phi_apply]
  congr 3
  rw [x.2.2, x.2.1]

lemma e_Phi (w : W) : e • Phi he φ w = Phi he φ w := (φ _).2.1

lemma ope_Phi (w : W) : op e • Phi he φ w = Phi he φ w := (φ _).2.2

lemma Phi_left (hφL : ∀ (c : he.Corner) (x y : cornerSub e W),
      (y : W) = c.1 • (x : W) → (φ y : W') = c.1 • (φ x : W')) (r : A) (v : W) :
    Phi he φ (r • e • v) = (e * r * e) • Phi he φ v := by
  rw [Phi_apply, Phi_apply]
  refine hφL (mkC he r) _ _ ?_
  show e • op e • r • e • v = (e * r * e) • e • op e • v
  rw [← smul_comm r (op e), ← smul_comm e (op e), smul_smul, smul_smul, smul_smul,
    mul_assoc (e * r) e e, he.eq, mul_assoc]

lemma Phi_right (hφR : ∀ (c : he.Corner) (x y : cornerSub e W),
      (y : W) = op c.1 • (x : W) → (φ y : W') = op c.1 • (φ x : W')) (r : A) (v : W) :
    Phi he φ (op r • op e • v) = op (e * r * e) • Phi he φ v := by
  rw [Phi_apply, Phi_apply]
  refine hφR (mkC he r) _ _ ?_
  show e • op e • op r • op e • v = op (e * r * e) • e • op e • v
  rw [← smul_comm e (op (e * r * e)), smul_smul (op e), smul_smul (op e * op r), smul_smul]
  congr 2
  simp only [← op_mul, mul_assoc]
  rw [← mul_assoc e e, he.eq]

variable {ι : Type*} (s : Finset ι) (p q : ι → A)

lemma decomp_left (hpq : ∑ i ∈ s, p i * e * q i = 1) (r : A) (v : W) :
    r • v = ∑ k ∈ s, (r * p k) • e • q k • v := by
  calc r • v = (r * ∑ i ∈ s, p i * e * q i) • v := by rw [hpq, mul_one]
    _ = _ := by
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, smul_smul]
      simp only [mul_assoc]

lemma decomp_right (hpq : ∑ i ∈ s, p i * e * q i = 1) (r : A) (v : W) :
    op r • v = ∑ k ∈ s, op (q k * r) • op e • op (p k) • v := by
  calc op r • v = op ((∑ i ∈ s, p i * e * q i) * r) • v := by rw [hpq, one_mul]
    _ = _ := by
      rw [Finset.sum_mul, Finset.op_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, smul_smul, ← op_mul, ← op_mul]
      simp only [mul_assoc]

omit [SMulCommClass A Aᵐᵒᵖ W] in
lemma double_sum (a b : ι → A) (y : W) :
    ∑ i ∈ s, ∑ j ∈ s, a i • op (b j) • y = (∑ i ∈ s, a i) • op (∑ j ∈ s, b j) • y := by
  simp only [Finset.op_sum, Finset.sum_smul, Finset.smul_sum]
  exact Finset.sum_comm

lemma recon (hpq : ∑ i ∈ s, p i * e * q i = 1) (w : W) :
    w = ∑ i ∈ s, ∑ j ∈ s, p i • op (q j) • (e • op e • (q i • op (p j) • w)) := by
  simp only [nf, double_sum]
  simp only [← mul_assoc, hpq, op_one, one_smul]

/-- the extension `w ↦ ∑ p_i φ(e q_i w p_j e) q_j`. -/
def ext : W →+ W' :=
  AddMonoidHom.mk' (fun w => ∑ i ∈ s, ∑ j ∈ s, p i • op (q j) • Phi he φ (q i • op (p j) • w))
    (by intro v w; simp only [smul_add, map_add, Finset.sum_add_distrib])

lemma ext_apply (w : W) :
    ext he φ s p q w = ∑ i ∈ s, ∑ j ∈ s, p i • op (q j) • Phi he φ (q i • op (p j) • w) := rfl

lemma ext_unique (hpq : ∑ i ∈ s, p i * e * q i = 1) (g : W →+ W')
    (hg1 : ∀ (a : A) (w : W), g (a • w) = a • g w)
    (hg2 : ∀ (a : A) (w : W), g (op a • w) = op a • g w)
    (hg3 : ∀ x : cornerSub e W, g x = φ x) (w : W) : g w = ext he φ s p q w := by
  conv_lhs => rw [recon s p q hpq w]
  simp only [map_sum, hg1, hg2, ext_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Phi_apply, ← hg3]
  simp only [hg1, hg2]

lemma ext_left (hpq : ∑ i ∈ s, p i * e * q i = 1)
    (hφL : ∀ (c : he.Corner) (x y : cornerSub e W),
      (y : W) = c.1 • (x : W) → (φ y : W') = c.1 • (φ x : W')) (a : A) (w : W) :
    ext he φ s p q (a • w) = a • ext he φ s p q w := by
  have h1 : ∀ i j, Phi he φ (q i • op (p j) • a • w) =
      ∑ k ∈ s, (e * (q i * a * p k) * e) • Phi he φ (q k • op (p j) • w) := by
    intro i j
    rw [← smul_comm a (op (p j)), smul_smul, decomp_left s p q hpq, map_sum]
    simp only [Phi_left he φ hφL]
  have h2 : ∀ k, ∑ i ∈ s, p i * (e * (q i * a * p k) * e) = a * p k * e := by
    intro k
    calc ∑ i ∈ s, p i * (e * (q i * a * p k) * e)
        = (∑ i ∈ s, p i * e * q i) * (a * p k * e) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by simp only [mul_assoc]
      _ = a * p k * e := by rw [hpq, one_mul]
  simp only [ext_apply, h1, Finset.smul_sum]
  simp only [← smul_comm _ (op (q _)), smul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul, h2, ← smul_smul, smul_comm e (op (q j)), e_Phi]

lemma ext_right (hpq : ∑ i ∈ s, p i * e * q i = 1)
    (hφR : ∀ (c : he.Corner) (x y : cornerSub e W),
      (y : W) = op c.1 • (x : W) → (φ y : W') = op c.1 • (φ x : W')) (a : A) (w : W) :
    ext he φ s p q (op a • w) = op a • ext he φ s p q w := by
  have h1 : ∀ i j, Phi he φ (q i • op (a * p j) • w) =
      ∑ k ∈ s, op (e * (q k * (a * p j)) * e) • Phi he φ (q i • op (p k) • w) := by
    intro i j
    rw [smul_comm (q i) (op (a * p j)), decomp_right s p q hpq, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Phi_right he φ hφR, ← smul_comm (q i) (op (p k))]
  have h2 : ∀ k, ∑ j ∈ s, e * (q k * (a * p j)) * e * q j = e * q k * a := by
    intro k
    calc ∑ j ∈ s, e * (q k * (a * p j)) * e * q j
        = (e * q k * a) * (∑ j ∈ s, p j * e * q j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [mul_assoc]
      _ = e * q k * a := by rw [hpq, mul_one]
  simp only [ext_apply, smul_smul (op (p _)) (op a), ← op_mul, h1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [smul_smul (op (q _)), ← op_mul]
  rw [← Finset.smul_sum, ← Finset.sum_smul, ← Finset.op_sum, h2, ← smul_comm (p i) (op a)]
  congr 1
  rw [op_mul, op_mul, ← smul_smul, ← smul_smul, ope_Phi, smul_smul, ← op_mul]

lemma ext_restrict (hpq : ∑ i ∈ s, p i * e * q i = 1)
    (hφL : ∀ (c : he.Corner) (x y : cornerSub e W),
      (y : W) = c.1 • (x : W) → (φ y : W') = c.1 • (φ x : W'))
    (hφR : ∀ (c : he.Corner) (x y : cornerSub e W),
      (y : W) = op c.1 • (x : W) → (φ y : W') = op c.1 • (φ x : W')) (x : cornerSub e W) :
    ext he φ s p q x = φ x := by
  have hx1 : e • (x : W) = x := x.2.1
  have hx2 : op e • (x : W) = x := x.2.2
  have h1 : ∀ i j, Phi he φ (q i • op (p j) • (x : W)) =
      (e * q i * e) • op (e * p j * e) • Phi he φ x := by
    intro i j
    conv_lhs => rw [← hx1, ← smul_comm e (op (p j)), Phi_left he φ hφL]
    congr 1
    conv_lhs => rw [← hx2, Phi_right he φ hφR]
  simp only [ext_apply, h1, nf, double_sum, Phi_of_mem]
  have h2 : ∑ i ∈ s, p i * (e * q i * e) = e := by
    calc ∑ i ∈ s, p i * (e * q i * e) = (∑ i ∈ s, p i * e * q i) * e := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by simp only [mul_assoc]
      _ = e := by rw [hpq, one_mul]
  have h3 : ∑ j ∈ s, e * p j * e * q j = e := by
    calc ∑ j ∈ s, e * p j * e * q j = e * (∑ i ∈ s, p i * e * q i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [mul_assoc]
      _ = e := by rw [hpq, mul_one]
  rw [h2, h3]
  rw [(φ x).2.2, (φ x).2.1]

lemma exists_decomp (A : Type u) [Ring A] (e : A)
    (hF : ∀ (M : Type u) [AddCommGroup M] [Module A M], (∀ m : M, e • m = 0) → ∀ m : M, m = 0) :
    ∃ (s : Finset A) (p : A → A), ∑ i ∈ s, p i * e * i = 1 := by
  set I : Submodule A A := Submodule.span A (Set.range fun b => e * b)
  have h := hF (A ⧸ I) (fun m => by
    induction m using Submodule.Quotient.induction_on with
    | H a =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨a, rfl⟩) (Submodule.Quotient.mk 1)
  rw [Submodule.Quotient.mk_eq_zero, Finsupp.mem_span_range_iff_exists_finsupp] at h
  obtain ⟨c, hc⟩ := h
  refine ⟨c.support, c, ?_⟩
  rw [← hc, Finsupp.sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_assoc]

end FF




end OMA.P_mo_255779

open OMA.P_mo_255779 in
theorem OMA.solution : type_of% @OMA.S_mo_255779.main := by
  intro A _ e he hF
  obtain ⟨s, p, hpq⟩ := exists_decomp A e hF
  refine ⟨fun W W' _ _ _ _ _ _ _ _ φ hφL hφR => ?_, fun N _ _ _ _ => ?_⟩
  · refine ⟨ext he φ s p id, ⟨ext_left he φ s p id hpq hφL, ext_right he φ s p id hpq hφR,
      ext_restrict he φ s p id hpq hφL hφR⟩, fun g hg => ?_⟩
    exact AddMonoidHom.ext fun w => ext_unique he φ s p id hpq g hg.1 hg.2.1 hg.2.2 w
  · exact ⟨Wt he N, inferInstance, inferInstance, inferInstance, inferInstance, psi he N,
      psi_left he N, psi_right he N⟩
