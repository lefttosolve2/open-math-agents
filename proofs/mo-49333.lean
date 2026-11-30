import OMAStatements.S_mo_49333
import Mathlib

namespace OMA_mo_49333_Proof

open TensorProduct OMA.S_mo_49333

private abbrev G := ZMod 3

section PiTensor

variable (k : Type) [Field k]

private def deltaFn {A : Type*} [DecidableEq A] (a : A) : A → k :=
  fun x => if x = a then 1 else 0

private lemma deltaFn_mul_self {A : Type*} [DecidableEq A] (a : A) :
    deltaFn (k := k) a * deltaFn (k := k) a = deltaFn (k := k) a := by
  ext x; simp only [Pi.mul_apply, deltaFn]; split_ifs <;> simp

private lemma deltaFn_mul_ne {A : Type*} [DecidableEq A] {a b : A} (h : a ≠ b) :
    deltaFn (k := k) a * deltaFn (k := k) b = 0 := by
  ext x; simp only [Pi.mul_apply, Pi.zero_apply, deltaFn]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) h
  · simp
  · simp
  · simp

private lemma sum_deltaFn {A : Type*} [Fintype A] [DecidableEq A] :
    (∑ a : A, deltaFn (k := k) a) = (1 : A → k) := by
  ext x; simp [Finset.sum_apply, deltaFn]

private lemma eq_sum_smul_deltaFn {A : Type*} [Fintype A] [DecidableEq A] (f : A → k) :
    f = ∑ a : A, f a • deltaFn (k := k) a := by
  ext x; simp [Finset.sum_apply, deltaFn]

private def piLeft {A B : Type*} : (A → k) →ₐ[k] (A × B → k) where
  toFun f p := f p.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def piRight {A B : Type*} : (B → k) →ₐ[k] (A × B → k) where
  toFun g p := g p.2
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private noncomputable def piTensorPi {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] :
    (A → k) ⊗[k] (B → k) ≃ₐ[k] (A × B → k) :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift (piLeft k) (piRight k) (fun _ _ => mul_comm _ _))
    { toFun := fun F => ∑ p : A × B, F p • (deltaFn (k := k) p.1 ⊗ₜ[k] deltaFn (k := k) p.2)
      map_one' := by
        change ∑ p : A × B, (1 : k) • (deltaFn (k := k) p.1 ⊗ₜ[k] deltaFn (k := k) p.2) =
          (1 : A → k) ⊗ₜ[k] (1 : B → k)
        rw [← sum_deltaFn (k := k) (A := A), ← sum_deltaFn (k := k) (A := B), TensorProduct.sum_tmul]
        simp_rw [TensorProduct.tmul_sum, one_smul]
        exact Fintype.sum_prod_type _
      map_mul' := fun F₁ F₂ => by
        simp only [Pi.mul_apply]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single p]
        · rw [deltaFn_mul_self, deltaFn_mul_self]
        · intro q _ hqp
          by_cases h1 : p.1 = q.1
          · have h2 : p.2 ≠ q.2 := fun h => hqp (Prod.ext h1 h).symm
            rw [deltaFn_mul_ne (k := k) h2, TensorProduct.tmul_zero, smul_zero]
          · rw [deltaFn_mul_ne (k := k) h1, TensorProduct.zero_tmul, smul_zero]
        · intro hp; exact absurd (Finset.mem_univ p) hp
      map_zero' := by simp
      map_add' := fun F₁ F₂ => by simp [add_smul, Finset.sum_add_distrib]
      commutes' := fun r => by
        change ∑ p : A × B, r • (deltaFn (k := k) p.1 ⊗ₜ[k] deltaFn (k := k) p.2) =
          algebraMap k ((A → k) ⊗[k] (B → k)) r
        rw [← Finset.smul_sum, Algebra.algebraMap_eq_smul_one]
        congr 1
        change ∑ p : A × B, deltaFn (k := k) p.1 ⊗ₜ[k] deltaFn (k := k) p.2 =
          (1 : A → k) ⊗ₜ[k] (1 : B → k)
        rw [← sum_deltaFn (k := k) (A := A), ← sum_deltaFn (k := k) (A := B), TensorProduct.sum_tmul]
        simp_rw [TensorProduct.tmul_sum]
        exact Fintype.sum_prod_type _ }
    (by
      ext F ⟨a, b⟩
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      change (Algebra.TensorProduct.lift (piLeft k) (piRight k) (fun _ _ => mul_comm _ _))
        (∑ p : A × B, F p • (deltaFn (k := k) p.1 ⊗ₜ[k] deltaFn (k := k) p.2)) (a, b) = F (a, b)
      rw [map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (a, b)]
      · change F (a, b) * (deltaFn (k := k) a a * deltaFn (k := k) b b) = F (a, b)
        simp [deltaFn]
      · intro p _ hp
        change F p * (deltaFn (k := k) p.1 a * deltaFn (k := k) p.2 b) = 0
        have h : deltaFn (k := k) p.1 a * deltaFn (k := k) p.2 b = 0 := by
          simp only [deltaFn]
          split_ifs with h1 h2
          · exact absurd (Prod.ext h1.symm h2.symm) hp
          · simp
          · simp
          · simp
        rw [h, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h)
    (by
      apply Algebra.TensorProduct.ext'
      intro f g
      change ∑ p : A × B,
          (f p.1 * g p.2) • (deltaFn (k := k) p.1 ⊗ₜ[k] deltaFn (k := k) p.2) = f ⊗ₜ[k] g
      conv_rhs => rw [eq_sum_smul_deltaFn (k := k) f, eq_sum_smul_deltaFn (k := k) g]
      rw [TensorProduct.sum_tmul]
      simp_rw [TensorProduct.tmul_sum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        smul_smul, mul_comm (g b)])

private lemma piTensorPi_tmul {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (f : A → k) (g : B → k) (p : A × B) :
    piTensorPi k (f ⊗ₜ[k] g) p = f p.1 * g p.2 := rfl

private def twistF (a b : G) : k := if a = 1 ∧ b = 1 then 2 else 1

private def phiFn (a b c : G) : k :=
  (twistF k b c * twistF k a (b + c)) / (twistF k (a + b) c * twistF k a b)

private lemma twistF_zero_left (b : G) : twistF k 0 b = 1 := by
  have h : (0 : G) ≠ 1 := by decide
  simp [twistF, h]

private lemma twistF_zero_right (a : G) : twistF k a 0 = 1 := by
  have h : (0 : G) ≠ 1 := by decide
  simp [twistF, h]

private lemma twistF_comm (a b : G) : twistF k a b = twistF k b a := by
  simp only [twistF, and_comm]

private lemma coboundary_pentagon (f : G → G → k) (hf0 : ∀ x y, f x y ≠ 0) (a b c d : G) :
    ((f c d * f b (c + d)) / (f (b + c) d * f b c)) *
    ((f (b + c) d * f a ((b + c) + d)) / (f (a + (b + c)) d * f a (b + c))) *
    ((f b c * f a (b + c)) / (f (a + b) c * f a b)) =
    ((f b (c + d) * f a (b + (c + d))) / (f (a + b) (c + d) * f a b)) *
    ((f c d * f (a + b) (c + d)) / (f ((a + b) + c) d * f (a + b) c)) := by
  have h1 : f (b + c) d * f b c ≠ 0 := mul_ne_zero (hf0 _ _) (hf0 _ _)
  have h2 : f (a + (b + c)) d * f a (b + c) ≠ 0 := mul_ne_zero (hf0 _ _) (hf0 _ _)
  have h3 : f (a + b) c * f a b ≠ 0 := mul_ne_zero (hf0 _ _) (hf0 _ _)
  have h4 : f (a + b) (c + d) * f a b ≠ 0 := mul_ne_zero (hf0 _ _) (hf0 _ _)
  have h5 : f (a + b + c) d * f (a + b) c ≠ 0 := mul_ne_zero (hf0 _ _) (hf0 _ _)
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero h1 h2) h3) (mul_ne_zero h4 h5),
    add_assoc a b c, add_assoc b c d]
  ring

private lemma coboundary_hex_left (f : G → G → k) (hf0 : ∀ x y, f x y ≠ 0)
    (hf_comm : ∀ x y, f x y = f y x) (a b c : G) :
    1 = ((f a b * f c (a + b)) / (f (c + a) b * f c a)) *
        ((f c b * f a (c + b)) / (f (a + c) b * f a c))⁻¹ *
        ((f b c * f a (b + c)) / (f (a + b) c * f a b)) := by
  rw [inv_div]
  have h1 : f (c + a) b * f c a ≠ 0 := mul_ne_zero (hf0 _ _) (hf0 _ _)
  have h2 : f c b * f a (c + b) ≠ 0 := mul_ne_zero (hf0 _ _) (hf0 _ _)
  have h3 : f (a + b) c * f a b ≠ 0 := mul_ne_zero (hf0 _ _) (hf0 _ _)
  rw [div_mul_div_comm, div_mul_div_comm, eq_div_iff (mul_ne_zero (mul_ne_zero h1 h2) h3),
    one_mul, add_comm c a, add_comm c b, hf_comm c a, hf_comm c (a + b), hf_comm c b]
  ring

private lemma coboundary_hex_right (f : G → G → k) (hf0 : ∀ x y, f x y ≠ 0)
    (hf_comm : ∀ x y, f x y = f y x) (a b c : G) :
    1 = ((f c a * f b (c + a)) / (f (b + c) a * f b c))⁻¹ *
        ((f a c * f b (a + c)) / (f (b + a) c * f b a)) *
        ((f b c * f a (b + c)) / (f (a + b) c * f a b))⁻¹ := by
  rw [inv_div, inv_div]
  have h1 : f c a * f b (c + a) ≠ 0 := mul_ne_zero (hf0 _ _) (hf0 _ _)
  have h2 : f (b + a) c * f b a ≠ 0 := mul_ne_zero (hf0 _ _) (hf0 _ _)
  have h3 : f b c * f a (b + c) ≠ 0 := mul_ne_zero (hf0 _ _) (hf0 _ _)
  rw [div_mul_div_comm, div_mul_div_comm, eq_div_iff (mul_ne_zero (mul_ne_zero h1 h2) h3),
    one_mul, add_comm c a, add_comm b a, hf_comm c a, hf_comm b a, hf_comm (b + c) a,
    hf_comm b (a + c)]
  ring

end PiTensor

section AbstractH

variable (k H : Type) [Field k] [Ring H] [Algebra k H] (e1 : H ≃ₐ[k] (G → k))

private noncomputable def e2 : H ⊗[k] H ≃ₐ[k] (G × G → k) :=
  (Algebra.TensorProduct.congr e1 e1).trans (piTensorPi k)

private noncomputable def e3 : (H ⊗[k] H) ⊗[k] H ≃ₐ[k] ((G × G) × G → k) :=
  (Algebra.TensorProduct.congr (e2 k H e1) e1).trans (piTensorPi k)

private noncomputable def e4 : ((H ⊗[k] H) ⊗[k] H) ⊗[k] H ≃ₐ[k] (((G × G) × G) × G → k) :=
  (Algebra.TensorProduct.congr (e3 k H e1) e1).trans (piTensorPi k)

private noncomputable def Δ_H : H →ₐ[k] H ⊗[k] H :=
  (e2 k H e1).symm.toAlgHom.comp
    { toFun := fun f p => e1 f (p.1 + p.2)
      map_one' := by ext p; simp
      map_mul' := fun _ _ => by ext p; simp
      map_zero' := by ext p; simp
      map_add' := fun _ _ => by ext p; simp
      commutes' := fun _ => by ext p; simp }

private def ε_H : H →ₐ[k] k where
  toFun f := e1 f 0
  map_one' := by simp
  map_mul' _ _ := by simp
  map_zero' := by simp
  map_add' _ _ := by simp
  commutes' _ := by simp

private def S_H : H →ₐ[k] Hᵐᵒᵖ where
  toFun f := MulOpposite.op (e1.symm (fun a => e1 f (-a)))
  map_one' := MulOpposite.unop_injective (e1.injective (by ext a; simp))
  map_mul' f g := MulOpposite.unop_injective (e1.injective (by
    ext a
    simp [mul_comm]))
  map_zero' := MulOpposite.unop_injective (e1.injective (by ext a; simp))
  map_add' f g := MulOpposite.unop_injective (e1.injective (by ext a; simp))
  commutes' r := MulOpposite.unop_injective (e1.injective (by ext a; simp))

private lemma ε_H_apply (f : H) : ε_H k H e1 f = e1 f 0 := rfl
private lemma S_H_apply (f : H) (a : G) : e1 (MulOpposite.unop (S_H k H e1 f)) a = e1 f (-a) := by
  change e1 (e1.symm (fun b => e1 f (-b))) a = e1 f (-a)
  rw [e1.apply_symm_apply]

private lemma e2_tmul (f g : H) (a b : G) : e2 k H e1 (f ⊗ₜ[k] g) (a, b) = e1 f a * e1 g b := by
  rw [e2, AlgEquiv.trans_apply,
    show Algebra.TensorProduct.congr e1 e1 (f ⊗ₜ[k] g) = e1 f ⊗ₜ[k] e1 g from rfl,
    piTensorPi_tmul]

private lemma e2_Δ (f : H) (a b : G) : e2 k H e1 (Δ_H k H e1 f) (a, b) = e1 f (a + b) := by
  rw [Δ_H, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, (e2 k H e1).apply_symm_apply]
  rfl

private lemma e3_tmul (x : H ⊗[k] H) (z : H) (a b c : G) :
    e3 k H e1 (x ⊗ₜ[k] z) ((a, b), c) = e2 k H e1 x (a, b) * e1 z c := by
  rw [e3, AlgEquiv.trans_apply,
    show Algebra.TensorProduct.congr (e2 k H e1) e1 (x ⊗ₜ[k] z) = e2 k H e1 x ⊗ₜ[k] e1 z from rfl,
    piTensorPi_tmul]

private lemma e4_tmul (x : (H ⊗[k] H) ⊗[k] H) (w : H) (a b c d : G) :
    e4 k H e1 (x ⊗ₜ[k] w) (((a, b), c), d) = e3 k H e1 x ((a, b), c) * e1 w d := by
  rw [e4, AlgEquiv.trans_apply,
    show Algebra.TensorProduct.congr (e3 k H e1) e1 (x ⊗ₜ[k] w) = e3 k H e1 x ⊗ₜ[k] e1 w from rfl,
    piTensorPi_tmul]

private lemma e1_map_one : e1 1 = 1 := map_one e1
private lemma e2_map_one : e2 k H e1 1 = 1 := map_one (e2 k H e1)
private lemma e3_map_one : e3 k H e1 1 = 1 := map_one (e3 k H e1)
private lemma e2_map_mul (x y : H ⊗[k] H) :
    e2 k H e1 (x * y) = e2 k H e1 x * e2 k H e1 y := (e2 k H e1).map_mul' x y
private lemma e3_map_mul (x y : (H ⊗[k] H) ⊗[k] H) :
    e3 k H e1 (x * y) = e3 k H e1 x * e3 k H e1 y := (e3 k H e1).map_mul' x y
private lemma e4_map_mul (x y : ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) :
    e4 k H e1 (x * y) = e4 k H e1 x * e4 k H e1 y := (e4 k H e1).map_mul' x y

private lemma e3_map_Δ_id (Δ : H →ₐ[k] H ⊗[k] H)
    (hΔ : ∀ f a b, e2 k H e1 (Δ f) (a, b) = e1 f (a + b))
    (x : H ⊗[k] H) (a b c : G) :
    e3 k H e1 (Algebra.TensorProduct.map Δ (AlgHom.id k H) x) ((a, b), c) =
      e2 k H e1 x (a + b, c) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; rfl
  | tmul f g => simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, e3_tmul, hΔ, e2_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]

private lemma e3_assoc_symm_map_id_Δ (Δ : H →ₐ[k] H ⊗[k] H)
    (hΔ : ∀ f a b, e2 k H e1 (Δ f) (a, b) = e1 f (a + b))
    (x : H ⊗[k] H) (a b c : G) :
    e3 k H e1 ((Algebra.TensorProduct.assoc k k k H H H).symm
      (Algebra.TensorProduct.map (AlgHom.id k H) Δ x)) ((a, b), c) =
      e2 k H e1 x (a, b + c) := by
  have haux : ∀ (f : H) (y : H ⊗[k] H),
      e3 k H e1 ((Algebra.TensorProduct.assoc k k k H H H).symm (f ⊗ₜ[k] y))
        ((a, b), c) = e1 f a * e2 k H e1 y (b, c) := by
    intro f y
    induction y using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero, Pi.zero_apply, Pi.zero_apply, mul_zero]
    | tmul g h =>
      rw [Algebra.TensorProduct.assoc_symm_tmul, e3_tmul, e2_tmul, e2_tmul, mul_assoc]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hy₁, hy₂, mul_add]
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]; rfl
  | tmul f g => simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, haux, hΔ, e2_tmul]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]

private lemma e2_comm (x : H ⊗[k] H) (a b : G) :
    e2 k H e1 (Algebra.TensorProduct.comm k H H x) (a, b) = e2 k H e1 x (b, a) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; rfl
  | tmul f g => rw [Algebra.TensorProduct.comm_tmul, e2_tmul, e2_tmul, mul_comm]
  | add x y hx hy => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]

private lemma e3_perm312 (x : (H ⊗[k] H) ⊗[k] H) (a b c : G) :
    e3 k H e1 (perm312 k H x) ((a, b), c) = e3 k H e1 x ((c, a), b) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; rfl
  | tmul xy z =>
    induction xy using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]; rfl
    | tmul u v =>
      rw [perm312, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.comm_tmul,
        e3_tmul, e2_tmul, e3_tmul, e2_tmul]
      ring
    | add u₁ u₂ hu₁ hu₂ =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hu₁, hu₂]
  | add x y hx hy => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]

private lemma e3_perm132 (x : (H ⊗[k] H) ⊗[k] H) (a b c : G) :
    e3 k H e1 (perm132 k H x) ((a, b), c) = e3 k H e1 x ((a, c), b) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; rfl
  | tmul xy z =>
    induction xy using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]; rfl
    | tmul u v =>
      rw [perm132, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.assoc_symm_tmul,
        e3_tmul, e2_tmul, e3_tmul, e2_tmul]
      ring
    | add u₁ u₂ hu₁ hu₂ =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hu₁, hu₂]
  | add x y hx hy => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]

private lemma e3_perm231 (x : (H ⊗[k] H) ⊗[k] H) (a b c : G) :
    e3 k H e1 (perm231 k H x) ((a, b), c) = e3 k H e1 x ((b, c), a) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; rfl
  | tmul xy z =>
    induction xy using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]; rfl
    | tmul u v =>
      rw [perm231, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.assoc_symm_tmul,
        e3_tmul, e2_tmul, e3_tmul, e2_tmul]
      ring
    | add u₁ u₂ hu₁ hu₂ =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hu₁, hu₂]
  | add x y hx hy => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]

private lemma e3_perm213 (x : (H ⊗[k] H) ⊗[k] H) (a b c : G) :
    e3 k H e1 (perm213 k H x) ((a, b), c) = e3 k H e1 x ((b, a), c) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; rfl
  | tmul xy z =>
    induction xy using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]; rfl
    | tmul u v =>
      rw [perm213, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.comm_tmul, AlgHom.id_apply, e3_tmul, e2_tmul, e3_tmul, e2_tmul]
      ring
    | add u₁ u₂ hu₁ hu₂ =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hu₁, hu₂]
  | add x y hx hy => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]

private lemma e3_embed12 (x : H ⊗[k] H) (a b c : G) :
    e3 k H e1 (embed12 k H x) ((a, b), c) = e2 k H e1 x (a, b) := by
  rw [embed12, Algebra.TensorProduct.includeLeft_apply, e3_tmul, e1_map_one, Pi.one_apply, mul_one]

private lemma e3_embed13 (x : H ⊗[k] H) (a b c : G) :
    e3 k H e1 (embed13 k H x) ((a, b), c) = e2 k H e1 x (a, c) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; rfl
  | tmul u v =>
    rw [embed13, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply,
      AlgHom.id_apply, e3_tmul, e2_tmul, e2_tmul, e1_map_one, Pi.one_apply, mul_one]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]

private lemma e3_embed23 (x : H ⊗[k] H) (a b c : G) :
    e3 k H e1 (embed23 k H x) ((a, b), c) = e2 k H e1 x (b, c) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; rfl
  | tmul u v =>
    rw [embed23, AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
      AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_symm_tmul,
      e3_tmul, e2_tmul, e2_tmul, e1_map_one, Pi.one_apply, one_mul]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]

private lemma e2_idEpsId (x : (H ⊗[k] H) ⊗[k] H) (a c : G) :
    e2 k H e1 (idEpsId k H (ε_H k H e1) x) (a, c) = e3 k H e1 x ((a, 0), c) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; rfl
  | tmul xy z =>
    induction xy using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero]; rfl
    | tmul u v =>
      rw [idEpsId, Algebra.TensorProduct.map_tmul, AlgHom.comp_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.rid_tmul, AlgHom.id_apply, e2_tmul, e3_tmul, e2_tmul,
        ε_H_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      ring
    | add u₁ u₂ hu₁ hu₂ =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hu₁, hu₂]
  | add x y hx hy => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]

private lemma e4_oneTensor3 (x : (H ⊗[k] H) ⊗[k] H) (a b c d : G) :
    e4 k H e1 (oneTensor3 k H x) (((a, b), c), d) = e3 k H e1 x ((b, c), d) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; rfl
  | tmul xy z =>
    induction xy using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero]; rfl
    | tmul u v =>
      rw [oneTensor3, AlgHom.comp_apply, AlgHom.comp_apply,
        Algebra.TensorProduct.includeRight_apply,
        AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_symm_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_symm_tmul,
        e4_tmul, e3_tmul, e2_tmul, e3_tmul, e2_tmul, e1_map_one, Pi.one_apply, one_mul]
    | add u₁ u₂ hu₁ hu₂ =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hu₁, hu₂]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]

private lemma e4_tensorOne3 (x : (H ⊗[k] H) ⊗[k] H) (a b c d : G) :
    e4 k H e1 (tensorOne3 k H x) (((a, b), c), d) = e3 k H e1 x ((a, b), c) := by
  rw [tensorOne3, Algebra.TensorProduct.includeLeft_apply, e4_tmul, e1_map_one, Pi.one_apply, mul_one]

private lemma e4_idDeltaId (Δ : H →ₐ[k] H ⊗[k] H)
    (hΔ : ∀ f a b, e2 k H e1 (Δ f) (a, b) = e1 f (a + b))
    (x : (H ⊗[k] H) ⊗[k] H) (a b c d : G) :
    e4 k H e1 (idDeltaId k H Δ x) (((a, b), c), d) = e3 k H e1 x ((a, b + c), d) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; rfl
  | tmul xy z =>
    rw [idDeltaId, Algebra.TensorProduct.map_tmul, AlgHom.comp_apply, AlgHom.id_apply,
      AlgEquiv.coe_toAlgHom, e4_tmul, e3_assoc_symm_map_id_Δ k H e1 Δ hΔ, e3_tmul]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]

private lemma e4_idIdDelta (Δ : H →ₐ[k] H ⊗[k] H)
    (hΔ : ∀ f a b, e2 k H e1 (Δ f) (a, b) = e1 f (a + b))
    (x : (H ⊗[k] H) ⊗[k] H) (a b c d : G) :
    e4 k H e1 (idIdDelta k H Δ x) (((a, b), c), d) = e3 k H e1 x ((a, b), c + d) := by
  have haux : ∀ (xy : H ⊗[k] H) (w : H ⊗[k] H),
      e4 k H e1 ((Algebra.TensorProduct.assoc k k k (H ⊗[k] H) H H).symm
        (xy ⊗ₜ[k] w)) (((a, b), c), d) = e2 k H e1 xy (a, b) * e2 k H e1 w (c, d) := by
    intro xy w
    induction w using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero, Pi.zero_apply, Pi.zero_apply, mul_zero]
    | tmul u v =>
      rw [Algebra.TensorProduct.assoc_symm_tmul, e4_tmul, e3_tmul, e2_tmul, mul_assoc]
    | add w₁ w₂ hw₁ hw₂ =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply,
        hw₁, hw₂, mul_add]
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; rfl
  | tmul xy z =>
    rw [idIdDelta, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.coe_toAlgHom, haux, hΔ, e3_tmul]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]

private lemma e4_deltaIdId (Δ : H →ₐ[k] H ⊗[k] H)
    (hΔ : ∀ f a b, e2 k H e1 (Δ f) (a, b) = e1 f (a + b))
    (x : (H ⊗[k] H) ⊗[k] H) (a b c d : G) :
    e4 k H e1 (deltaIdId k H Δ x) (((a, b), c), d) = e3 k H e1 x ((a + b, c), d) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; rfl
  | tmul xy z =>
    rw [deltaIdId, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, e4_tmul,
      e3_map_Δ_id k H e1 Δ hΔ, e3_tmul]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]

private lemma antipodeLeft_eval (x : H ⊗[k] H) (a : G) :
    e1 (antipodeLeftMap k H (S_H k H e1) 1 x) a = e2 k H e1 x (-a, a) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; rfl
  | tmul f g =>
    simp only [antipodeLeftMap, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      mul_one, map_mul, Pi.mul_apply, S_H_apply, e2_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]

private lemma antipodeRight_eval (x : H ⊗[k] H) (a : G) :
    e1 (antipodeRightMap k H (S_H k H e1) 1 x) a = e2 k H e1 x (a, -a) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; rfl
  | tmul f g =>
    simp only [antipodeRightMap, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      mul_one, map_mul, Pi.mul_apply, S_H_apply, e2_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]

private lemma antipodePhi_eval (x : (H ⊗[k] H) ⊗[k] H) (a : G) :
    e1 (antipodePhiMap k H (S_H k H e1) 1 1 x) a = e3 k H e1 x ((a, -a), a) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; rfl
  | tmul xy z =>
    simp only [antipodePhiMap, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      mul_one, map_mul, Pi.mul_apply, antipodeRight_eval, e3_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]

private lemma antipodePhiInv_eval (x : (H ⊗[k] H) ⊗[k] H) (a : G) :
    e1 (antipodePhiInvMap k H (S_H k H e1) 1 1 x) a = e3 k H e1 x ((-a, a), -a) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; rfl
  | tmul xy z =>
    simp only [antipodePhiInvMap, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      mul_one, map_mul, Pi.mul_apply, antipodeLeft_eval, S_H_apply, e3_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]

private lemma lid_map_ε_id (x : H ⊗[k] H) (a : G) :
    e1 (Algebra.TensorProduct.lid k H
      (Algebra.TensorProduct.map (ε_H k H e1) (AlgHom.id k H) x)) a = e2 k H e1 x (0, a) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]; rfl
  | tmul f g =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.lid_tmul,
      map_smul, Pi.smul_apply, smul_eq_mul, ε_H_apply, e2_tmul]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]

private lemma rid_map_id_ε (x : H ⊗[k] H) (a : G) :
    e1 (Algebra.TensorProduct.rid k k H
      (Algebra.TensorProduct.map (AlgHom.id k H) (ε_H k H e1) x)) a = e2 k H e1 x (a, 0) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]; rfl
  | tmul f g =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.rid_tmul,
      map_smul, Pi.smul_apply, smul_eq_mul, ε_H_apply, e2_tmul, mul_comm]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]

private lemma e2_one_unit (a b : G) : e2 k H e1 (1 : (H ⊗[k] H)ˣ).val (a, b) = 1 := by
  rw [Units.val_one, e2_map_one]
  rfl

variable [CharZero k]

private lemma twistF_ne_zero (a b : G) : twistF k a b ≠ 0 := by
  unfold twistF; split_ifs
  · exact two_ne_zero
  · exact one_ne_zero

private lemma phiFn_ne_zero (a b c : G) : phiFn k a b c ≠ 0 := by
  unfold phiFn
  exact div_ne_zero (mul_ne_zero (twistF_ne_zero k _ _) (twistF_ne_zero k _ _))
    (mul_ne_zero (twistF_ne_zero k _ _) (twistF_ne_zero k _ _))

private noncomputable def Φ_H : ((H ⊗[k] H) ⊗[k] H)ˣ :=
  Units.map (e3 k H e1).symm.toMonoidHom
    { val := fun p => phiFn k p.1.1 p.1.2 p.2
      inv := fun p => (phiFn k p.1.1 p.1.2 p.2)⁻¹
      val_inv := by ext ⟨⟨a, b⟩, c⟩; exact mul_inv_cancel₀ (phiFn_ne_zero k a b c)
      inv_val := by ext ⟨⟨a, b⟩, c⟩; exact inv_mul_cancel₀ (phiFn_ne_zero k a b c) }

private lemma e3_Φ_val (a b c : G) : e3 k H e1 (Φ_H k H e1).val ((a, b), c) = phiFn k a b c := by
  rw [show (Φ_H k H e1).val = (e3 k H e1).symm (fun p => phiFn k p.1.1 p.1.2 p.2) from rfl,
    (e3 k H e1).apply_symm_apply]

private lemma e3_Φ_inv (a b c : G) :
    e3 k H e1 (Φ_H k H e1).inv ((a, b), c) = (phiFn k a b c)⁻¹ := by
  rw [show (Φ_H k H e1).inv = (e3 k H e1).symm (fun p => (phiFn k p.1.1 p.1.2 p.2)⁻¹) from rfl,
    (e3 k H e1).apply_symm_apply]

private noncomputable def Q_ex
    (Δ : H →ₐ[k] H ⊗[k] H) (hΔ : ∀ f a b, e2 k H e1 (Δ f) (a, b) = e1 f (a + b))
    (Φ : ((H ⊗[k] H) ⊗[k] H)ˣ)
    (hΦ_val : ∀ a b c, e3 k H e1 Φ.val ((a, b), c) = phiFn k a b c)
    (hΦ_inv : ∀ a b c, e3 k H e1 Φ.inv ((a, b), c) = (phiFn k a b c)⁻¹)
    (R : (H ⊗[k] H)ˣ) (hR : ∀ a b, e2 k H e1 R.val (a, b) = 1) :
    TriangularQuasiHopfAlgebra k H where
  Δ := Δ
  ε := ε_H k H e1
  Φ := Φ
  S := S_H k H e1
  α := 1
  β := 1
  R := R
  counit_left h := by
    apply e1.injective
    funext a
    rw [lid_map_ε_id, hΔ, zero_add]
  counit_right h := by
    apply e1.injective
    funext a
    rw [rid_map_id_ε, hΔ, add_zero]
  quasi_coassoc h := by
    apply (e3 k H e1).injective
    funext ⟨⟨a, b⟩, c⟩
    rw [e3_map_mul, e3_map_mul, Pi.mul_apply, Pi.mul_apply,
      e3_assoc_symm_map_id_Δ k H e1 Δ hΔ, e3_map_Δ_id k H e1 Δ hΔ, hΔ, hΔ, add_assoc, mul_comm]
  phi_counit := by
    apply (e2 k H e1).injective
    funext ⟨a, c⟩
    rw [e2_map_one, Pi.one_apply, e2_idEpsId, hΦ_val, phiFn,
      zero_add, add_zero, twistF_zero_left, twistF_zero_right, one_mul, mul_one,
      div_self (twistF_ne_zero k a c)]
  pentagon := by
    apply (e4 k H e1).injective
    funext ⟨⟨⟨a, b⟩, c⟩, d⟩
    rw [e4_map_mul, e4_map_mul, e4_map_mul, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply,
      e4_oneTensor3, e4_idDeltaId k H e1 Δ hΔ, e4_tensorOne3,
      e4_idIdDelta k H e1 Δ hΔ, e4_deltaIdId k H e1 Δ hΔ,
      hΦ_val, hΦ_val, hΦ_val, hΦ_val, hΦ_val]
    exact coboundary_pentagon k (twistF k) (twistF_ne_zero k) a b c d
  antipode_left h := by
    apply e1.injective
    funext a
    rw [antipodeLeft_eval, hΔ, neg_add_cancel, map_smul e1, e1_map_one, Pi.smul_apply,
      Pi.one_apply, smul_eq_mul, mul_one, ε_H_apply]
  antipode_right h := by
    apply e1.injective
    funext a
    rw [antipodeRight_eval, hΔ, add_neg_cancel, map_smul e1, e1_map_one, Pi.smul_apply,
      Pi.one_apply, smul_eq_mul, mul_one, ε_H_apply]
  antipode_phi := by
    apply e1.injective
    funext a
    rw [e1_map_one, Pi.one_apply, antipodePhi_eval, hΦ_val, phiFn,
      neg_add_cancel, add_neg_cancel, twistF_zero_left, twistF_zero_right,
      twistF_comm k (-a) a, mul_one, one_mul, div_self (twistF_ne_zero k a (-a))]
  antipode_phi_inv := by
    apply e1.injective
    funext a
    rw [e1_map_one, Pi.one_apply, antipodePhiInv_eval, hΦ_inv, phiFn,
      add_neg_cancel, neg_add_cancel, twistF_zero_left, twistF_zero_right,
      twistF_comm k (-a) a, mul_one, one_mul, div_self (twistF_ne_zero k a (-a)), inv_one]
  quasi_cocomm h := by
    apply (e2 k H e1).injective
    funext ⟨a, b⟩
    rw [e2_map_mul, e2_map_mul, Pi.mul_apply, Pi.mul_apply,
      e2_comm, hΔ, hΔ, hR, mul_one, one_mul, add_comm]
  hexagon_left := by
    apply (e3 k H e1).injective
    funext ⟨⟨a, b⟩, c⟩
    rw [e3_map_Δ_id k H e1 Δ hΔ, e3_map_mul, e3_map_mul, e3_map_mul, e3_map_mul,
      Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply,
      e3_perm312, e3_embed13, e3_perm132, e3_embed23,
      hΦ_val, hΦ_inv, hΦ_val, hR, hR, hR, mul_one, mul_one]
    exact coboundary_hex_left k (twistF k) (twistF_ne_zero k) (twistF_comm k) a b c
  hexagon_right := by
    apply (e3 k H e1).injective
    funext ⟨⟨a, b⟩, c⟩
    rw [e3_assoc_symm_map_id_Δ k H e1 Δ hΔ, e3_map_mul, e3_map_mul, e3_map_mul, e3_map_mul,
      Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply,
      e3_perm231, e3_embed13, e3_perm213, e3_embed12,
      hΦ_inv, hΦ_val, hΦ_inv, hR, hR, hR, mul_one, mul_one]
    exact coboundary_hex_right k (twistF k) (twistF_ne_zero k) (twistF_comm k) a b c
  triangular := by
    apply (e2 k H e1).injective
    funext ⟨a, b⟩
    rw [e2_map_mul, Pi.mul_apply, e2_comm, hR, hR, e2_map_one, Pi.one_apply, mul_one]

include e1 in
private lemma build_main_from_equiv :
    ∃ (Q : TriangularQuasiHopfAlgebra k H),
      Module.finrank k H = 3 ∧
      Q.Φ.val ≠ 1 ∧
      Q.R.val = 1 := by
  let Q := Q_ex k H e1 (Δ_H k H e1) (e2_Δ k H e1) (Φ_H k H e1)
    (e3_Φ_val k H e1) (e3_Φ_inv k H e1) 1 (e2_one_unit k H e1)
  refine ⟨Q, ?_, ?_, ?_⟩
  · rw [e1.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card]
    decide
  · intro h
    have hval := congrArg (fun x => e3 k H e1 x ((1, 1), 2)) h
    rw [show Q.Φ = Φ_H k H e1 from rfl, e3_Φ_val, e3_map_one, Pi.one_apply] at hval
    have h12 : (1 : G) + 2 = 0 := by decide
    have h11 : (1 : G) + 1 = 2 := by decide
    have h21 : (2 : G) ≠ 1 := by decide
    have hphi : phiFn k 1 1 2 = (2 : k)⁻¹ := by
      unfold phiFn
      rw [h12, h11, twistF_zero_right]
      have ha : twistF k 1 2 = 1 := by simp [twistF, h21]
      have hb : twistF k 2 2 = 1 := by simp [twistF, h21]
      have hc : twistF k 1 1 = 2 := by simp [twistF]
      rw [ha, hb, hc, one_mul, one_mul, one_div]
    rw [hphi] at hval
    have h2 : (2 : k) = 1 := by
      have h' := congrArg (· * (2 : k)) hval
      rw [inv_mul_cancel₀ two_ne_zero, one_mul] at h'
      exact h'.symm
    exact one_ne_zero (by linear_combination h2)
  · apply (e2 k H e1).injective
    funext ⟨a, b⟩
    rw [show Q.R = 1 from rfl, e2_one_unit, e2_map_one]
    rfl

end AbstractH

end OMA_mo_49333_Proof

theorem OMA.solution : type_of% @OMA.S_mo_49333.main := by
  obtain ⟨Q, hQ⟩ := OMA_mo_49333_Proof.build_main_from_equiv ℚ (ZMod 3 → ℚ) AlgEquiv.refl
  exact ⟨ZMod 3 → ℚ, inferInstance, inferInstance, Q, hQ⟩
