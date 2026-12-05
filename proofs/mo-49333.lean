import OMAStatements.S_mo_49333
import Mathlib

namespace OMA.Sol49333

open TensorProduct OMA.S_mo_49333

abbrev G : Type := ZMod 3

def H : Type := G → ℚ

instance instRingH : Ring H := inferInstanceAs (Ring (G → ℚ))
instance instAlgH : Algebra ℚ H := inferInstanceAs (Algebra ℚ (G → ℚ))

def toPi : H ≃ₐ[ℚ] (G → ℚ) := (AlgEquiv.refl : (G → ℚ) ≃ₐ[ℚ] (G → ℚ))

lemma toPi_apply (f : H) (a : G) : toPi f a = f a := rfl
lemma H_mul_apply (f g : H) (a : G) : (f * g) a = f a * g a := rfl
lemma H_one_apply (a : G) : (1 : H) a = 1 := rfl
lemma H_smul_apply (r : ℚ) (f : H) (a : G) : (r • f) a = r * f a := rfl
lemma H_add_apply (f g : H) (a : G) : (f + g) a = f a + g a := rfl
lemma H_zero_apply (a : G) : (0 : H) a = 0 := rfl

noncomputable def psr (A : Type) [Ring A] [Algebra ℚ A] : A ⊗[ℚ] H ≃ₐ[ℚ] (G → A) :=
  (Algebra.TensorProduct.congr AlgEquiv.refl toPi).trans
    (Algebra.TensorProduct.piScalarRight ℚ ℚ A G)

lemma psr_tmul (A : Type) [Ring A] [Algebra ℚ A] (x : A) (h : H) (c : G) :
    psr A (x ⊗ₜ[ℚ] h) c = h c • x := rfl

noncomputable def e2 : H ⊗[ℚ] H ≃ₐ[ℚ] (G → G → ℚ) :=
  (psr H).trans (AlgEquiv.piCongrRight (fun _ => toPi))

lemma e2_tmul (f g : H) (b a : G) : e2 (f ⊗ₜ[ℚ] g) b a = g b * f a := rfl

noncomputable def e3 : (H ⊗[ℚ] H) ⊗[ℚ] H ≃ₐ[ℚ] (G → G → G → ℚ) :=
  (psr (H ⊗[ℚ] H)).trans (AlgEquiv.piCongrRight (fun _ => e2))

lemma e3_tmul (y : H ⊗[ℚ] H) (h : H) (c b a : G) :
    e3 (y ⊗ₜ[ℚ] h) c b a = h c * e2 y b a := by
  simp [e3, psr_tmul]

noncomputable def e4 : ((H ⊗[ℚ] H) ⊗[ℚ] H) ⊗[ℚ] H ≃ₐ[ℚ] (G → G → G → G → ℚ) :=
  (psr ((H ⊗[ℚ] H) ⊗[ℚ] H)).trans (AlgEquiv.piCongrRight (fun _ => e3))

lemma e4_tmul (y : (H ⊗[ℚ] H) ⊗[ℚ] H) (h : H) (d c b a : G) :
    e4 (y ⊗ₜ[ℚ] h) d c b a = h d * e3 y c b a := by
  simp [e4, psr_tmul]

-- comm transport
lemma e2_comm (y : H ⊗[ℚ] H) (b a : G) :
    e2 (Algebra.TensorProduct.comm ℚ H H y) b a = e2 y a b := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul f g => simp [e2_tmul, mul_comm]
  | add x y hx hy => simp [map_add, hx, hy]

def addPB : H →ₐ[ℚ] (G → G → ℚ) where
  toFun f := fun b a => f (a + b)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

noncomputable def Δ' : H →ₐ[ℚ] H ⊗[ℚ] H :=
  (e2.symm : (G → G → ℚ) →ₐ[ℚ] H ⊗[ℚ] H).comp addPB

lemma addPB_apply (f : H) (b a : G) : addPB f b a = f (a + b) := rfl

lemma e2_Δ (f : H) (b a : G) : e2 (Δ' f) b a = f (a + b) := by
  simp [Δ', addPB_apply]

def ε' : H →ₐ[ℚ] ℚ where
  toFun f := f 0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma ε'_apply (f : H) : ε' f = f 0 := rfl

def S' : H →ₐ[ℚ] Hᵐᵒᵖ where
  toFun f := MulOpposite.op (fun a => f (-a) : H)
  map_one' := rfl
  map_mul' f g := by
    apply MulOpposite.unop_injective
    funext a
    exact mul_comm _ _
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma S'_apply (f : H) (a : G) : MulOpposite.unop (S' f) a = f (-a) := rfl

-- counit transports
lemma lid_transport (y : H ⊗[ℚ] H) (a : G) :
    (Algebra.TensorProduct.lid ℚ H (Algebra.TensorProduct.map ε' (AlgHom.id ℚ H) y)) a
      = e2 y a 0 := by
  induction y using TensorProduct.induction_on with
  | zero => simp; rfl
  | tmul f g => simp [e2_tmul, ε'_apply, H_smul_apply, mul_comm]
  | add x y hx hy => simp [map_add, hx, hy, H_add_apply]

lemma rid_transport (y : H ⊗[ℚ] H) (a : G) :
    (Algebra.TensorProduct.rid ℚ ℚ H (Algebra.TensorProduct.map (AlgHom.id ℚ H) ε' y)) a
      = e2 y 0 a := by
  induction y using TensorProduct.induction_on with
  | zero => simp; rfl
  | tmul f g => simp [e2_tmul, ε'_apply, H_smul_apply]
  | add x y hx hy => simp [map_add, hx, hy, H_add_apply]

-- L1
lemma e3_assoc_symm (f : H) (z : H ⊗[ℚ] H) (c b a : G) :
    e3 ((Algebra.TensorProduct.assoc ℚ ℚ ℚ H H H).symm (f ⊗ₜ[ℚ] z)) c b a
      = e2 z c b * f a := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul g h => simp [e3_tmul, e2_tmul, mul_assoc]
  | add x y hx hy => simp [tmul_add, map_add, hx, hy, add_mul]

-- L2
lemma e4_assoc_symm (y z : H ⊗[ℚ] H) (d c b a : G) :
    e4 ((Algebra.TensorProduct.assoc ℚ ℚ ℚ (H ⊗[ℚ] H) H H).symm (y ⊗ₜ[ℚ] z)) d c b a
      = e2 z d c * e2 y b a := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul g h => simp [e4_tmul, e3_tmul, e2_tmul, mul_assoc]
  | add x y hx hy => simp [tmul_add, map_add, hx, hy, add_mul]

-- T3a
lemma e3_idDelta (y : H ⊗[ℚ] H) (c b a : G) :
    e3 ((Algebra.TensorProduct.assoc ℚ ℚ ℚ H H H).symm
        (Algebra.TensorProduct.map (AlgHom.id ℚ H) Δ' y)) c b a = e2 y (b + c) a := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul f g => simp [e3_assoc_symm, e2_Δ, e2_tmul]
  | add x y hx hy => simp [map_add, hx, hy]

-- T3b
lemma e3_deltaId (y : H ⊗[ℚ] H) (c b a : G) :
    e3 (Algebra.TensorProduct.map Δ' (AlgHom.id ℚ H) y) c b a = e2 y c (a + b) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul f g => simp [e3_tmul, e2_Δ, e2_tmul]
  | add x y hx hy => simp [map_add, hx, hy]

-- T4
lemma e2_idEpsId (x : (H ⊗[ℚ] H) ⊗[ℚ] H) (c a : G) :
    e2 (idEpsId ℚ H ε' x) c a = e3 x c 0 a := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul y h => simp [idEpsId, e3_tmul, e2_tmul, rid_transport]
  | add x y hx hy => simp [map_add, hx, hy]

-- T5
lemma e4_oneTensor3 (x : (H ⊗[ℚ] H) ⊗[ℚ] H) (d c b a : G) :
    e4 (oneTensor3 ℚ H x) d c b a = e3 x d c b := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul y h => simp [oneTensor3, e4_tmul, e3_tmul, e3_assoc_symm, H_one_apply]
  | add x y hx hy => simp [map_add, hx, hy]

lemma e4_idDeltaId (x : (H ⊗[ℚ] H) ⊗[ℚ] H) (d c b a : G) :
    e4 (idDeltaId ℚ H Δ' x) d c b a = e3 x d (b + c) a := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul y h => simp [idDeltaId, e4_tmul, e3_tmul, e3_idDelta]
  | add x y hx hy => simp [map_add, hx, hy]

lemma e4_tensorOne3 (x : (H ⊗[ℚ] H) ⊗[ℚ] H) (d c b a : G) :
    e4 (tensorOne3 ℚ H x) d c b a = e3 x c b a := by
  simp [tensorOne3, e4_tmul, H_one_apply]

lemma e4_idIdDelta (x : (H ⊗[ℚ] H) ⊗[ℚ] H) (d c b a : G) :
    e4 (idIdDelta ℚ H Δ' x) d c b a = e3 x (c + d) b a := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul y h => simp [idIdDelta, e4_assoc_symm, e3_tmul, e2_Δ]
  | add x y hx hy => simp [map_add, hx, hy]

lemma e4_deltaIdId (x : (H ⊗[ℚ] H) ⊗[ℚ] H) (d c b a : G) :
    e4 (deltaIdId ℚ H Δ' x) d c b a = e3 x d c (a + b) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul y h => simp [deltaIdId, e4_tmul, e3_tmul, e3_deltaId]
  | add x y hx hy => simp [map_add, hx, hy]

-- T8 perms
lemma e3_perm312 (x : (H ⊗[ℚ] H) ⊗[ℚ] H) (c b a : G) :
    e3 (perm312 ℚ H x) c b a = e3 x b a c := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul y h =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul f g => simp [perm312, e3_tmul, e2_tmul]; ring
    | add y1 y2 h1 h2 => simp only [add_tmul, map_add, Pi.add_apply, h1, h2]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

lemma e3_perm132 (x : (H ⊗[ℚ] H) ⊗[ℚ] H) (c b a : G) :
    e3 (perm132 ℚ H x) c b a = e3 x b c a := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul y h =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul f g => simp [perm132, e3_tmul, e2_tmul]; ring
    | add y1 y2 h1 h2 => simp only [add_tmul, map_add, Pi.add_apply, h1, h2]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

lemma e3_perm231 (x : (H ⊗[ℚ] H) ⊗[ℚ] H) (c b a : G) :
    e3 (perm231 ℚ H x) c b a = e3 x a c b := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul y h =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul f g => simp [perm231, e3_tmul, e2_tmul]; ring
    | add y1 y2 h1 h2 => simp only [add_tmul, map_add, Pi.add_apply, h1, h2]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

lemma e3_perm213 (x : (H ⊗[ℚ] H) ⊗[ℚ] H) (c b a : G) :
    e3 (perm213 ℚ H x) c b a = e3 x c a b := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul y h => simp [perm213, e3_tmul, e2_comm]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

-- T6 antipode maps
lemma antiL (y : H ⊗[ℚ] H) (a : G) :
    antipodeLeftMap ℚ H S' 1 y a = e2 y a (-a) := by
  induction y using TensorProduct.induction_on with
  | zero => simp; rfl
  | tmul f g => simp [antipodeLeftMap, e2_tmul, H_mul_apply, S'_apply, mul_comm]
  | add x y hx hy => simp [map_add, hx, hy, H_add_apply]

lemma antiR (y : H ⊗[ℚ] H) (a : G) :
    antipodeRightMap ℚ H S' 1 y a = e2 y (-a) a := by
  induction y using TensorProduct.induction_on with
  | zero => simp; rfl
  | tmul f g => simp [antipodeRightMap, e2_tmul, H_mul_apply, S'_apply, mul_comm]
  | add x y hx hy => simp [map_add, hx, hy, H_add_apply]

lemma antiPhi (x : (H ⊗[ℚ] H) ⊗[ℚ] H) (a : G) :
    antipodePhiMap ℚ H S' 1 1 x a = e3 x a (-a) a := by
  induction x using TensorProduct.induction_on with
  | zero => simp; rfl
  | tmul y h => simp [antipodePhiMap, e3_tmul, H_mul_apply, antiR, mul_comm]
  | add x y hx hy => simp [map_add, hx, hy, H_add_apply]

lemma antiPhiInv (x : (H ⊗[ℚ] H) ⊗[ℚ] H) (a : G) :
    antipodePhiInvMap ℚ H S' 1 1 x a = e3 x (-a) a (-a) := by
  induction x using TensorProduct.induction_on with
  | zero => simp; rfl
  | tmul y h => simp [antipodePhiInvMap, e3_tmul, H_mul_apply, antiL, S'_apply, mul_comm]
  | add x y hx hy => simp [map_add, hx, hy, H_add_apply]

-- the symmetric normalized 2-cochain
def J (a b : G) : ℚ := if a = 1 ∧ b = 1 then 2 else 1

-- its coboundary
def φ (a b c : G) : ℚ := J b c * J a (b + c) / (J (a + b) c * J a b)

lemma φ_ne : ∀ a b c : G, φ a b c ≠ 0 := by decide +kernel

lemma φ_pent : ∀ a b c d : G,
    φ b c d * φ a (b + c) d * φ a b c = φ a b (c + d) * φ (a + b) c d := by decide +kernel

lemma φ_norm : ∀ a c : G, φ a 0 c = 1 := by decide +kernel

lemma φ_anti : ∀ a : G, φ a (-a) a = 1 := by decide +kernel

lemma φ_anti' : ∀ a : G, (φ (-a) a (-a))⁻¹ = 1 := by decide +kernel

lemma φ_hexL : ∀ a b c : G, φ c a b * (φ a c b)⁻¹ * φ a b c = 1 := by decide +kernel

lemma φ_hexR : ∀ a b c : G, (φ b c a)⁻¹ * φ b a c * (φ a b c)⁻¹ = 1 := by decide +kernel

lemma φ_nontriv : φ 1 1 2 ≠ 1 := by decide +kernel

def FF : G → G → G → ℚ := fun c b a => φ a b c
def FFi : G → G → G → ℚ := fun c b a => (φ a b c)⁻¹

lemma FF_apply (c b a : G) : FF c b a = φ a b c := rfl
lemma FFi_apply (c b a : G) : FFi c b a = (φ a b c)⁻¹ := rfl

lemma FF_mul : FF * FFi = 1 := by
  funext c b a
  simp [FF, FFi, φ_ne]

lemma FFi_mul : FFi * FF = 1 := by
  funext c b a
  simp [FF, FFi, φ_ne]

noncomputable def ΦU : ((H ⊗[ℚ] H) ⊗[ℚ] H)ˣ where
  val := e3.symm FF
  inv := e3.symm FFi
  val_inv := by rw [← map_mul, FF_mul, map_one]
  inv_val := by rw [← map_mul, FFi_mul, map_one]

lemma e3_ΦU : e3 ΦU.val = FF := AlgEquiv.apply_symm_apply e3 FF
lemma e3_ΦUi : e3 ΦU.inv = FFi := AlgEquiv.apply_symm_apply e3 FFi

noncomputable def Q : TriangularQuasiHopfAlgebra ℚ H where
  Δ := Δ'
  ε := ε'
  Φ := ΦU
  S := S'
  α := 1
  β := 1
  R := 1
  counit_left h := by
    funext a
    rw [lid_transport, e2_Δ, zero_add]
  counit_right h := by
    funext a
    rw [rid_transport, e2_Δ, add_zero]
  quasi_coassoc h := by
    apply e3.injective
    funext c b a
    simp only [map_mul, Pi.mul_apply, e3_idDelta, e3_deltaId, e2_Δ, e3_ΦU]
    rw [add_assoc, mul_comm]
  phi_counit := by
    apply e2.injective
    funext c a
    rw [e2_idEpsId, e3_ΦU, map_one]
    exact φ_norm a c
  pentagon := by
    apply e4.injective
    funext d c b a
    simp only [map_mul, Pi.mul_apply, e4_oneTensor3, e4_idDeltaId, e4_tensorOne3, e4_idIdDelta,
      e4_deltaIdId, e3_ΦU]
    exact φ_pent a b c d
  antipode_left h := by
    funext a
    rw [antiL, e2_Δ]
    simp [ε'_apply, H_smul_apply, H_one_apply]
  antipode_right h := by
    funext a
    rw [antiR, e2_Δ]
    simp [ε'_apply, H_smul_apply, H_one_apply]
  antipode_phi := by
    funext a
    rw [antiPhi, e3_ΦU]
    exact φ_anti a
  antipode_phi_inv := by
    funext a
    rw [antiPhiInv, e3_ΦUi]
    exact φ_anti' a
  quasi_cocomm h := by
    apply e2.injective
    funext b a
    simp [e2_comm, e2_Δ, add_comm]
  hexagon_left := by
    apply e3.injective
    funext c b a
    simp only [Units.val_one, map_one, mul_one, map_mul, Pi.mul_apply, e3_perm312, e3_perm132,
      e3_ΦU, e3_ΦUi, Pi.one_apply]
    exact (φ_hexL a b c).symm
  hexagon_right := by
    apply e3.injective
    funext c b a
    simp only [Units.val_one, map_one, mul_one, map_mul, Pi.mul_apply, e3_perm231, e3_perm213,
      e3_ΦU, e3_ΦUi, Pi.one_apply]
    exact (φ_hexR a b c).symm
  triangular := by simp

end OMA.Sol49333

theorem OMA.solution : type_of% @OMA.S_mo_49333.main := by
  refine ⟨OMA.Sol49333.H, OMA.Sol49333.instRingH, OMA.Sol49333.instAlgH, OMA.Sol49333.Q,
    ?_, ?_, rfl⟩
  · exact OMA.Sol49333.toPi.toLinearEquiv.finrank_eq.trans (by simp)
  · intro h
    have h2 := congrArg (fun x => OMA.Sol49333.e3 x 2 1 1) h
    simp only [map_one, Pi.one_apply] at h2
    exact OMA.Sol49333.φ_nontriv (by simpa [OMA.Sol49333.FF_apply] using
      (congrFun (congrFun (congrFun OMA.Sol49333.e3_ΦU 2) 1) 1).symm.trans h2)

