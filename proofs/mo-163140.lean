import OMAStatements.S_mo_163140
import Mathlib

open scoped TensorProduct
open OMA.S_mo_163140

namespace F6

def TA : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {M | M 1 0 = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    simp [ha, hb]
  one_mem' := by simp
  zero_mem' := by simp
  algebraMap_mem' := by
    intro r
    simp [Matrix.algebraMap_eq_diagonal]

abbrev A := TA

def mk (p q r : ℚ) : A := ⟨Matrix.of ![![p, q], ![0, r]], show (Matrix.of ![![p, q], ![0, r]] : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 by simp⟩

def c11 (u : A) : ℚ := u.1 0 0
def c12 (u : A) : ℚ := u.1 0 1
def c22 (u : A) : ℚ := u.1 1 1

theorem ext3 {u v : A} (h1 : c11 u = c11 v) (h2 : c12 u = c12 v) (h3 : c22 u = c22 v) : u = v := by
  apply Subtype.ext
  have hu : u.1 1 0 = 0 := u.2
  have hv : v.1 1 0 = 0 := v.2
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all [c11, c12, c22]

@[simp] theorem c11_mul (u v : A) : c11 (u * v) = c11 u * c11 v := by
  have hu : u.1 1 0 = 0 := u.2
  have hv : v.1 1 0 = 0 := v.2
  simp [c11, Matrix.mul_apply, Fin.sum_univ_two, hv]
@[simp] theorem c22_mul (u v : A) : c22 (u * v) = c22 u * c22 v := by
  have hu : u.1 1 0 = 0 := u.2
  simp [c22, Matrix.mul_apply, Fin.sum_univ_two, hu]
@[simp] theorem c12_mul (u v : A) : c12 (u * v) = c11 u * c12 v + c12 u * c22 v := by
  simp [c12, c11, c22, Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem c11_add (u v : A) : c11 (u + v) = c11 u + c11 v := rfl
@[simp] theorem c12_add (u v : A) : c12 (u + v) = c12 u + c12 v := rfl
@[simp] theorem c22_add (u v : A) : c22 (u + v) = c22 u + c22 v := rfl
@[simp] theorem c11_smul (r : ℚ) (u : A) : c11 (r • u) = r * c11 u := by simp [c11]
@[simp] theorem c12_smul (r : ℚ) (u : A) : c12 (r • u) = r * c12 u := by simp [c12]
@[simp] theorem c22_smul (r : ℚ) (u : A) : c22 (r • u) = r * c22 u := by simp [c22]
@[simp] theorem c11_one : c11 (1 : A) = 1 := by simp [c11]
@[simp] theorem c12_one : c12 (1 : A) = 0 := by simp [c12]
@[simp] theorem c22_one : c22 (1 : A) = 1 := by simp [c22]
@[simp] theorem c11_mk (p q r : ℚ) : c11 (mk p q r) = p := by simp [c11, mk]
@[simp] theorem c12_mk (p q r : ℚ) : c12 (mk p q r) = q := by simp [c12, mk]
@[simp] theorem c22_mk (p q r : ℚ) : c22 (mk p q r) = r := by simp [c22, mk]

@[simp] theorem c11_zero : c11 (0 : A) = 0 := rfl
@[simp] theorem c12_zero : c12 (0 : A) = 0 := rfl
@[simp] theorem c22_zero : c22 (0 : A) = 0 := rfl

abbrev e : A := mk 1 0 0
abbrev a : A := mk 0 1 0
abbrev f : A := mk 0 0 1

end F6

namespace F6

abbrev B := Enveloping ℚ A

def tp (u v : A) : B := u ⊗ₜ[ℚ] MulOpposite.op v

theorem tp_mul (p q r s : A) : tp p q * tp r s = tp (p * r) (s * q) := by
  simp [tp, Algebra.TensorProduct.tmul_mul_tmul]

theorem tp_add_left (u u' v : A) : tp (u + u') v = tp u v + tp u' v := by
  simp [tp, TensorProduct.add_tmul]
theorem tp_add_right (u v v' : A) : tp u (v + v') = tp u v + tp u v' := by
  simp [tp, TensorProduct.tmul_add]
theorem tp_smul_left (r : ℚ) (u v : A) : tp (r • u) v = r • tp u v := by
  simp [tp, TensorProduct.smul_tmul']
theorem tp_smul_right (r : ℚ) (u v : A) : tp u (r • v) = r • tp u v := by
  simp [tp, TensorProduct.tmul_smul]

theorem mul_tp (u v : A) : (envelopingMul ℚ A (tp u v) : BimoduleSelf ℚ A) = (u * v : A) := by
  show (BimoduleSelf.envelopingActionAlgHom ℚ A (tp u v)) (1 : A) = u * v
  simp [tp, BimoduleSelf.envelopingActionAlgHom, BimoduleSelf.rightMulAlgHom]

def C11 : A →ₗ[ℚ] ℚ where
  toFun := c11
  map_add' := c11_add
  map_smul' := fun r u => by simp
def C12 : A →ₗ[ℚ] ℚ where
  toFun := c12
  map_add' := c12_add
  map_smul' := fun r u => by simp
def C22 : A →ₗ[ℚ] ℚ where
  toFun := c22
  map_add' := c22_add
  map_smul' := fun r u => by simp

def lf (F G : A →ₗ[ℚ] ℚ) : B →ₗ[ℚ] ℚ :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun u (v : Aᵐᵒᵖ) => F u * G v.unop)
    (fun u u' v => by simp [add_mul])
    (fun r u v => by simp [mul_assoc])
    (fun u v v' => by simp [mul_add])
    (fun r u v => by simp [mul_left_comm]))

@[simp] theorem lf_tp (F G : A →ₗ[ℚ] ℚ) (u v : A) : lf F G (tp u v) = F u * G v := by
  simp [lf, tp]

theorem tp_expand (u v : A) : tp u v =
    (c11 u * c11 v) • tp e e + (c11 u * c12 v) • tp e a + (c11 u * c22 v) • tp e f
    + (c12 u * c11 v) • tp a e + (c12 u * c12 v) • tp a a + (c12 u * c22 v) • tp a f
    + (c22 u * c11 v) • tp f e + (c22 u * c12 v) • tp f a + (c22 u * c22 v) • tp f f := by
  have hu : u = c11 u • e + c12 u • a + c22 u • f := ext3 (by simp) (by simp) (by simp)
  have hv : v = c11 v • e + c12 v • a + c22 v • f := ext3 (by simp) (by simp) (by simp)
  conv_lhs => rw [hu, hv]
  simp only [tp_add_left, tp_add_right, tp_smul_left, tp_smul_right, smul_smul]
  module

end F6

namespace F6

@[simp] theorem C11_apply (u : A) : C11 u = c11 u := rfl
@[simp] theorem C12_apply (u : A) : C12 u = c12 u := rfl
@[simp] theorem C22_apply (u : A) : C22 u = c22 u := rfl

theorem B_expand (x : B) : x =
    lf C11 C11 x • tp e e + lf C11 C12 x • tp e a + lf C11 C22 x • tp e f
    + lf C12 C11 x • tp a e + lf C12 C12 x • tp a a + lf C12 C22 x • tp a f
    + lf C22 C11 x • tp f e + lf C22 C12 x • tp f a + lf C22 C22 x • tp f f := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    have : (u ⊗ₜ[ℚ] v : B) = tp u v.unop := rfl
    rw [this]
    simp only [lf_tp, C11_apply, C12_apply, C22_apply]
    exact tp_expand u v.unop
  | add x y hx hy =>
    simp only [map_add, add_smul]
    conv_lhs => rw [hx, hy]
    module

theorem B_ext {x y : B}
    (h1 : lf C11 C11 x = lf C11 C11 y) (h2 : lf C11 C12 x = lf C11 C12 y) (h3 : lf C11 C22 x = lf C11 C22 y)
    (h4 : lf C12 C11 x = lf C12 C11 y) (h5 : lf C12 C12 x = lf C12 C12 y) (h6 : lf C12 C22 x = lf C12 C22 y)
    (h7 : lf C22 C11 x = lf C22 C11 y) (h8 : lf C22 C12 x = lf C22 C12 y) (h9 : lf C22 C22 x = lf C22 C22 y) :
    x = y := by
  rw [B_expand x, B_expand y, h1, h2, h3, h4, h5, h6, h7, h8, h9]


def Phi : B →ₗ[ℚ] B :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun u (v : Aᵐᵒᵖ) => c12 v.unop • tp (u * e) f)
    (fun u u' v => by simp [add_mul, tp_add_left, smul_add])
    (fun r u v => by simp only [smul_mul_assoc, tp_smul_left]; exact smul_comm _ _ _)
    (fun u v v' => by simp [add_smul])
    (fun r u v => by simp [mul_smul]))

@[simp] theorem Phi_tp (u v : A) : Phi (tp u v) = c12 v • tp (u * e) f := by
  simp [Phi, tp]

def Mu (x : B) : A := envelopingMul ℚ A x

theorem Mu_add (x y : B) : Mu (x + y) = Mu x + Mu y := map_add _ _ _
theorem Mu_zero : Mu 0 = 0 := map_zero _
theorem Mu_tp (u v : A) : Mu (tp u v) = u * v := mul_tp u v

theorem Mu_entries (x : B) :
    c11 (Mu x) = lf C11 C11 x ∧ c12 (Mu x) = lf C11 C12 x + lf C12 C22 x ∧
    c22 (Mu x) = lf C22 C22 x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [Mu_zero, map_zero]; exact ⟨rfl, by simp [c12], rfl⟩
  | tmul u v =>
    have : (u ⊗ₜ[ℚ] v : B) = tp u v.unop := rfl
    rw [this, Mu_tp]
    simp only [lf_tp, C11_apply, C12_apply, C22_apply, c11_mul, c12_mul, c22_mul]
    simp
  | add x y hx hy =>
    rw [Mu_add]
    simp only [c11_add, c12_add, c22_add, map_add]
    obtain ⟨h1, h2, h3⟩ := hx
    obtain ⟨k1, k2, k3⟩ := hy
    rw [h1, h2, h3, k1, k2, k3]
    refine ⟨rfl, by ring, rfl⟩

end F6

namespace F6

theorem mul_e (u : A) : u * e = c11 u • e := ext3 (by simp) (by simp) (by simp)
theorem f_mul (q : A) : f * q = c22 q • f := ext3 (by simp) (by simp) (by simp)

def om : B := tp e a - tp a f
def rho3 : B := tp e e + tp f f

theorem key_tp (u v : A) : Phi (tp u v) * om = tp u v * rho3 - lf C11 C11 (tp u v) • tp e e
    - (lf C11 C12 (tp u v) + lf C12 C22 (tp u v)) • tp a f - lf C22 C22 (tp u v) • tp f f := by
  apply B_ext <;>
  simp [om, rho3, Phi_tp, tp_mul, mul_sub, mul_add, add_mul, smul_mul_assoc, map_sub, map_add, map_smul, lf_tp] <;>
  ring

theorem key (x : B) : Phi x * om = x * rho3 - lf C11 C11 x • tp e e
    - (lf C11 C12 x + lf C12 C22 x) • tp a f - lf C22 C22 x • tp f f := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => exact key_tp u v.unop
  | add x y hx hy =>
    simp only [map_add, add_mul, add_smul]
    rw [hx, hy]
    module

theorem Phi_mul_tp (p q : A) (x : B) :
    Phi (tp p q * x) = tp p q * Phi x + (c12 q * lf C11 C11 x) • tp (p * e) f := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    have : (u ⊗ₜ[ℚ] v : B) = tp u v.unop := rfl
    rw [this, tp_mul]
    simp only [Phi_tp, lf_tp, C11_apply, c12_mul, mul_e, f_mul, mul_assoc, tp_mul, mul_smul_comm,
      tp_smul_left, tp_smul_right, smul_mul_assoc, smul_smul]
    module
  | add x y hx hy =>
    simp only [mul_add, map_add, hx, hy, add_smul]
    module

theorem Phi_mul (b x : B) (hx : lf C11 C11 x = 0) : Phi (b * x) = b * Phi x := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    have : (u ⊗ₜ[ℚ] v : B) = tp u v.unop := rfl
    rw [this, Phi_mul_tp, hx]; simp
  | add x y hx hy =>
    simp only [add_mul, map_add, hx, hy]

theorem lam_om (c : B) : lf C11 C22 (om * c) = 0 := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    have : (u ⊗ₜ[ℚ] v : B) = tp u v.unop := rfl
    rw [this]
    simp [om, tp_mul, sub_mul, map_sub, lf_tp]
  | add x y hx hy => simp [mul_add, hx, hy]

theorem Phi_om : lf C11 C22 (Phi om) = 1 := by
  simp [om, map_sub, Phi_tp, lf_tp]

end F6

namespace F6

def toA (u : BimoduleSelf ℚ A) : A := u

theorem smul_tp (p q : A) (u : BimoduleSelf ℚ A) :
    toA (tp p q • u) = p * toA u * q := by
  show (BimoduleSelf.envelopingActionAlgHom ℚ A (tp p q)) (toA u) = p * toA u * q
  simp [tp, BimoduleSelf.envelopingActionAlgHom, BimoduleSelf.rightMulAlgHom, mul_assoc]

def zB : B := tp f a + tp a e

theorem comm_z (q : A) : tp q 1 * zB = tp 1 q * zB := by
  apply B_ext <;>
  simp [zB, mul_add, tp_mul, lf_tp]

def gA : BimoduleSelf ℚ A →ₗ[B] B where
  toFun u := tp (toA u) 1 * zB
  map_add' u v := by
    show tp (toA u + toA v) 1 * zB = tp (toA u) 1 * zB + tp (toA v) 1 * zB
    rw [tp_add_left, add_mul]
  map_smul' b u := by
    induction b using TensorProduct.induction_on with
    | zero =>
      have h0 : (0 : B) • u = (0 : BimoduleSelf ℚ A) := zero_smul B u
      have h1 : toA ((0 : B) • u) = 0 := by rw [h0]; rfl
      show tp (toA ((0 : B) • u)) 1 * zB = (0 : B) * (tp (toA u) 1 * zB)
      rw [h1, zero_mul]; simp [tp]
    | tmul p q =>
      have : (p ⊗ₜ[ℚ] q : B) = tp p q.unop := rfl
      rw [this]
      simp only [RingHom.id_apply, smul_eq_mul]
      rw [smul_tp]
      show tp (p * toA u * q.unop) 1 * zB = tp p q.unop * (tp (toA u) 1 * zB)
      have h1 : tp (p * toA u * q.unop) 1 = tp (p * toA u) 1 * tp q.unop 1 := by
        rw [tp_mul]; simp
      have h2 : tp p q.unop * tp (toA u) 1 = tp (p * toA u) q.unop := by
        rw [tp_mul]; simp
      rw [h1, mul_assoc, comm_z, ← mul_assoc, ← mul_assoc, h2]
      congr 1
      rw [tp_mul]
      simp
    | add x y hx hy =>
      have hx' : tp (toA (x • u)) 1 * zB = x * (tp (toA u) 1 * zB) := hx
      have hy' : tp (toA (y • u)) 1 * zB = y * (tp (toA u) 1 * zB) := hy
      have e1 : toA ((x + y) • u) = toA (x • u) + toA (y • u) := by rw [add_smul]; rfl
      show tp (toA ((x + y) • u)) 1 * zB = (x + y) * (tp (toA u) 1 * zB)
      rw [e1, tp_add_left, add_mul, hx', hy', add_mul]

end F6

namespace F6
open CategoryTheory

abbrev Kmod : Submodule B B := LinearMap.ker (envelopingMul ℚ A)

theorem envelopingMul_surj : Function.Surjective (envelopingMul ℚ A) := by
  intro y
  refine ⟨tp (toA y) 1, ?_⟩
  have h := mul_tp (toA y) 1
  rw [mul_one] at h
  exact h

theorem mem_K_iff (x : B) : x ∈ Kmod ↔ Mu x = 0 := Iff.rfl

theorem om_mem : om ∈ Kmod := by
  rw [mem_K_iff]
  have h : Mu om = Mu (tp e a) - Mu (tp a f) := map_sub (envelopingMul ℚ A) _ _
  rw [h, Mu_tp, Mu_tp]
  have h1 : e * a = a := ext3 (by simp) (by simp) (by simp)
  have h2 : a * f = a := ext3 (by simp) (by simp) (by simp)
  rw [h1, h2, sub_self]

theorem K_entry (x : B) (hx : x ∈ Kmod) : lf C11 C11 x = 0 := by
  have h : Mu x = 0 := hx
  have := (Mu_entries x).1
  rw [h] at this
  exact this.symm

def fK : Kmod →ₗ[B] B where
  toFun x := Phi x.1
  map_add' x y := by simp
  map_smul' b x := by
    simp only [RingHom.id_apply, smul_eq_mul]
    exact Phi_mul b x.1 (K_entry x.1 x.2)

theorem ext1_nontrivial :
    ¬ Subsingleton (Abelian.Ext.{0} (ModuleCat.of B (BimoduleSelf ℚ A)) (ModuleCat.of B B) 1) := by
  intro hsub
  have hS := LinearMap.shortExact_shortComplexKer.{0} envelopingMul_surj
  have h := Abelian.Ext.contravariant_sequence_exact₁ hS (ModuleCat.of B B)
    (Abelian.Ext.mk₀ (ModuleCat.ofHom fK)) (n₁ := 1) (by simp) (Subsingleton.elim _ _)
  obtain ⟨x₂, hx₂⟩ := h
  have hx2 : x₂ = Abelian.Ext.mk₀ (Abelian.Ext.homEquiv₀ x₂) := (Abelian.Ext.mk₀_homEquiv₀_apply x₂).symm
  rw [hx2, Abelian.Ext.mk₀_comp_mk₀] at hx₂
  have hinj := (Abelian.Ext.mk₀_bijective _ _).1 hx₂
  have key := congrArg (fun φ => φ.hom ⟨om, om_mem⟩) hinj
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply] at key
  have hh : (Abelian.Ext.homEquiv₀ x₂).hom om = om * (Abelian.Ext.homEquiv₀ x₂).hom 1 := by
    have := map_smul (Abelian.Ext.homEquiv₀ x₂).hom om (1 : B)
    simpa using this
  have k2 : (Abelian.Ext.homEquiv₀ x₂).hom om = Phi om := key
  have := lam_om ((Abelian.Ext.homEquiv₀ x₂).hom 1)
  rw [← hh, k2, Phi_om] at this
  exact one_ne_zero this

end F6

namespace F6
open CategoryTheory

theorem ext0_nontrivial :
    ¬ Subsingleton (Abelian.Ext.{0} (ModuleCat.of B (BimoduleSelf ℚ A)) (ModuleCat.of B B) 0) := by
  intro hsub
  have h0 : Abelian.Ext.mk₀ (ModuleCat.ofHom gA) = (0 : Abelian.Ext.{0} (ModuleCat.of B (BimoduleSelf ℚ A)) (ModuleCat.of B B) 0) := Subsingleton.elim _ _
  rw [Abelian.Ext.mk₀_eq_zero_iff] at h0
  have h1 := congrArg (fun φ => φ.hom (show BimoduleSelf ℚ A from (1 : A))) h0
  have h2 : tp (toA (show BimoduleSelf ℚ A from (1 : A))) 1 * zB = 0 := h1
  have h3 : toA (show BimoduleSelf ℚ A from (1 : A)) = 1 := rfl
  rw [h3] at h2
  have h4 := congrArg (lf C22 C12) h2
  have h5 : tp (1 : A) 1 * zB = zB := by
    have : tp (1 : A) 1 = 1 := by simp [tp, Algebra.TensorProduct.one_def]
    rw [this, one_mul]
  rw [h5] at h4
  simp [zB, lf_tp] at h4

theorem one_eq : (1 : B) = tp e e + tp e f + tp f e + tp f f := by
  have : (1 : B) = tp 1 1 := by simp [tp, Algebra.TensorProduct.one_def]
  rw [this]
  apply B_ext <;> simp [lf_tp]

theorem ef_mem : tp e f ∈ Kmod := by
  rw [mem_K_iff, Mu_tp]
  exact ext3 (by simp) (by simp) (by simp)
theorem fe_mem : tp f e ∈ Kmod := by
  rw [mem_K_iff, Mu_tp]
  exact ext3 (by simp) (by simp) (by simp)

def sig : (Fin 3 → B) →ₗ[B] B where
  toFun b := b 0 * tp e f + b 1 * tp f e + b 2 * om
  map_add' x y := by simp [add_mul]; abel
  map_smul' c x := by simp [mul_assoc, mul_add]

def sK : (Fin 3 → B) →ₗ[B] Kmod :=
  LinearMap.codRestrict Kmod sig (fun b => by
    have h0 : b 0 * tp e f ∈ Kmod := by
      have := Submodule.smul_mem Kmod (b 0) ef_mem
      simpa using this
    have h1 : b 1 * tp f e ∈ Kmod := by
      have := Submodule.smul_mem Kmod (b 1) fe_mem
      simpa using this
    have h2 : b 2 * om ∈ Kmod := by
      have := Submodule.smul_mem Kmod (b 2) om_mem
      simpa using this
    exact Kmod.add_mem (Kmod.add_mem h0 h1) h2)

def rR (c : B) : Kmod →ₗ[B] B where
  toFun x := x.1 * c
  map_add' x y := by simp [add_mul]
  map_smul' b x := by simp [mul_assoc]

def iK : Kmod →ₗ[B] (Fin 3 → B) := LinearMap.pi ![rR (tp e f), rR (tp f e), fK]

theorem split_id : sK.comp iK = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hx := x.2
  have e1 : lf C11 C11 x.1 = 0 := K_entry x.1 hx
  have hM : Mu x.1 = 0 := hx
  have e2 := (Mu_entries x.1).2.1
  have e3 := (Mu_entries x.1).2.2
  rw [hM] at e2 e3
  have hk := key x.1
  have eef : tp e f * tp e f = tp e f := by rw [tp_mul]; congr 1 <;> exact ext3 (by simp) (by simp) (by simp)
  have efe : tp f e * tp f e = tp f e := by rw [tp_mul]; congr 1 <;> exact ext3 (by simp) (by simp) (by simp)
  have e2' : lf C11 C12 x.1 + lf C12 C22 x.1 = 0 := by
    have : c12 (0 : A) = 0 := rfl
    rw [← e2]; rfl
  have e3' : lf C22 C22 x.1 = 0 := by
    rw [← e3]; rfl
  rw [e1, e2', e3', zero_smul, zero_smul, zero_smul, sub_zero, sub_zero, sub_zero] at hk
  show x.1 * tp e f * tp e f + x.1 * tp f e * tp f e + Phi x.1 * om = x.1
  rw [hk, mul_assoc, mul_assoc, eef, efe]
  unfold rho3
  rw [← mul_add, ← mul_add]
  have : tp e f + tp f e + (tp e e + tp f f) = 1 := by rw [one_eq]; abel
  rw [this, mul_one]

instance : Module.Projective B Kmod :=
  Module.Projective.of_split iK sK split_id

end F6

open F6 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163140.main) := by
  intro H
  have hq : QuasiFree ℚ A := (inferInstance : Module.Projective B Kmod)
  obtain ⟨d, hd⟩ := H ℚ A hq
  by_cases h0 : d = 0
  · exact ext1_nontrivial (hd 1 (by omega))
  · exact ext0_nontrivial (hd 0 (fun h => h0 h.symm))
