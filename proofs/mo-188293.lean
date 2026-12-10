import OMAStatements.S_mo_188293
import Mathlib

-- Problem: mo-188293
-- Upstream: https://mathoverflow.net/questions/188293
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_188293

open OMA.S_mo_188293
open scoped TensorProduct

section General

variable {V : Type} [LieRing V] [LieAlgebra ℚ V]

local instance : Inhabited V := ⟨0⟩

omit [LieAlgebra ℚ V] in
theorem jac (x y z : V) : ⁅x, ⁅y,z⁆⁆ + ⁅y, ⁅z,x⁆⁆ + ⁅z, ⁅x,y⁆⁆ = 0 := by
  exact lie_jacobi x y z

theorem alt_skew (m : V →ₗ[ℚ] V →ₗ[ℚ] V) (h : ∀ x, m x x = 0) (x y : V) :
    m x y = -m y x := by
  have H := h (x+y)
  simp only [map_add, LinearMap.add_apply, h, zero_add, add_zero] at H
  exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using H)

theorem ad_add (m : V →ₗ[ℚ] V →ₗ[ℚ] V) (x y : V) :
    ad2 m (x+y) = ad2 m x + ad2 m y := by
  ext u v
  simp [ad2]
  abel

theorem ad_zero (m : V →ₗ[ℚ] V →ₗ[ℚ] V) : ad2 m 0 = 0 := by
  ext u v
  simp [ad2]

theorem first (δ : V →ₗ[ℚ] V ⊗[ℚ] V) (hd : IsLieBialgebra δ)
    (m : V →ₗ[ℚ] V →ₗ[ℚ] V) (d : V →ₗ[ℚ] V ⊗[ℚ] V) :
    IsFirstOrderDeformation δ m d ↔ IsDef2Cocycle δ m d := by
  rcases hd with ⟨hs,hj,hc⟩
  constructor
  · rintro ⟨ha,hb,hd,hk,hl⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro x
      simpa [dualBracket] using congrArg Prod.snd (ha (x,0))
    · intro x
      simpa [dualCobracket] using congrArg Prod.snd (hd (x,0))
    · intro x y z
      simpa [dualBracket, dCE21, add_assoc, add_left_comm, add_comm] using congrArg Prod.snd (hb (x,0) (y,0) (z,0))
    · intro x y
      have H := congrArg Prod.snd (hl (x,0) (y,0))
      simp only [dualCobracket, dualBracket, dualAd2, Prod.snd_sub, lie_zero, zero_lie,
        zero_add, map_zero, add_zero, ad_zero, LinearMap.zero_apply] at H
      unfold dCoCE21 dCE12
      abel_nf at H ⊢
      linear_combination (norm := abel) H
    · ext x
      simpa [dCoCE12, hj, LinearMap.add_apply] using congrArg Prod.snd (hk (x,0))
  · rintro ⟨ha,hb,hk,hl,hm⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · rintro ⟨x,y⟩
      simp [dualBracket, ha]
      rw [← lie_skew x y]
      abel
    · rintro ⟨x,a⟩ ⟨y,b⟩ ⟨z,c⟩
      have H := hk x y z
      unfold dCE21 at H
      have A := jac x y c
      have B := jac y z a
      have C := jac z x b
      simp only [dualBracket, Prod.mk_add_mk, Prod.mk_eq_zero, lie_add]
      refine ⟨jac x y z, ?_⟩
      linear_combination (norm := abel) H + A + B + C
    · rintro ⟨x,a⟩
      simp [dualCobracket, hs, hb, add_comm]
    · rintro ⟨x,a⟩
      have H := LinearMap.congr_fun hm x
      simpa [dCoCE12, hj, LinearMap.add_apply] using H
    · rintro ⟨x,a⟩ ⟨y,b⟩
      have H := hl x y
      unfold dCoCE21 dCE12 at H
      simp only [dualBracket, dualAd2, dualCobracket, Prod.mk_sub_mk, Prod.mk.injEq, map_add]
      refine ⟨hc x y, ?_⟩
      linear_combination (norm := abel) H + hc x b + hc a y

end General
end OMA.Aux_mo_188293

namespace OMA.Aux_mo_188293
open OMA.S_mo_188293
open scoped TensorProduct
section General
variable {V : Type} [LieRing V] [LieAlgebra ℚ V]

theorem gauge (δ : V →ₗ[ℚ] V ⊗[ℚ] V)
    (m n : V →ₗ[ℚ] V →ₗ[ℚ] V) (d e : V →ₗ[ℚ] V ⊗[ℚ] V) :
    AreGaugeEquivalent δ m n d e ↔ IsDef2Coboundary δ (n-m) (e-d) := by
  constructor
  · rintro ⟨f,h,k⟩
    refine ⟨-f, ?_, ?_⟩
    · ext x y
      have H := congrArg Prod.snd (h (x,0) (y,0))
      simp [dualBracket] at H
      simp [dCE11]
      rw [← lie_skew (f x) y, ← lie_skew x (f y)] at H
      linear_combination (norm := abel) -H
    · ext x
      have H := congrArg Prod.snd (k (x,0))
      simp [dualCobracket] at H
      simp [dCoCE11]
      linear_combination (norm := abel) -H
  · rintro ⟨f,h,k⟩
    refine ⟨-f, ?_, ?_⟩
    · rintro ⟨x,a⟩ ⟨y,b⟩
      have H := LinearMap.congr_fun (LinearMap.congr_fun h x) y
      simp [dCE11] at H
      simp [dualBracket, lie_add, add_lie]
      rw [← lie_skew (f x) y, ← lie_skew x (f y)] at H
      linear_combination (norm := abel) -H
    · rintro ⟨x,a⟩
      have H := LinearMap.congr_fun k x
      simp [dCoCE11] at H
      simp [dualCobracket]
      linear_combination (norm := abel) -H

theorem second_mp (δ : V →ₗ[ℚ] V ⊗[ℚ] V) (hd : IsLieBialgebra δ)
    (m n : V →ₗ[ℚ] V →ₗ[ℚ] V) (d e : V →ₗ[ℚ] V ⊗[ℚ] V) :
    IsSecondOrderDeformation δ m n d e →
      IsDef2Cocycle δ m d ∧
      (∀ x : V, n x x = 0) ∧
      (∀ x : V, tensorSwap (e x) = -e x) ∧
      (∀ x y z : V, dCE21 n x y z = -obs31 m x y z) ∧
      (∀ x y : V, dCoCE21 δ n x y + dCE12 e x y = -obs22 m d x y) ∧
      (dCoCE12 δ e = -obs13 d) := by
  rcases hd with ⟨hs,hj,hc⟩
  rintro ⟨ha,hb,hk,hl,hm⟩
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro x
    simpa [trunc3Bracket] using congrArg (fun p : V × V × V => p.2.1) (ha (x,0,0))
  · intro x
    simpa [trunc3Cobracket] using congrArg (fun p => p.2.1) (hk (x,0,0))
  · intro x y z
    have H := congrArg (fun p : V × V × V => p.2.1) (hb (x,0,0) (y,0,0) (z,0,0))
    simp [trunc3Bracket] at H
    unfold dCE21
    linear_combination (norm := abel) H
  · intro x y
    have H := congrArg (fun p => p.2.1) (hm (x,0,0) (y,0,0))
    simp [trunc3Bracket, trunc3Ad2, trunc3Cobracket, ad_zero] at H
    unfold dCoCE21 dCE12
    linear_combination (norm := abel) H
  · ext x
    simpa [dCoCE12, hj] using congrArg (fun p => p.2.1) (hl (x,0,0))
  · intro x
    simpa [trunc3Bracket] using congrArg (fun p : V × V × V => p.2.2) (ha (x,0,0))
  · intro x
    simpa [trunc3Cobracket] using congrArg (fun p => p.2.2) (hk (x,0,0))
  · intro x y z
    have H := congrArg (fun p : V × V × V => p.2.2) (hb (x,0,0) (y,0,0) (z,0,0))
    simp [trunc3Bracket] at H
    unfold dCE21 obs31
    linear_combination (norm := abel) H
  · intro x y
    have H := congrArg (fun p => p.2.2) (hm (x,0,0) (y,0,0))
    simp [trunc3Bracket, trunc3Ad2, trunc3Cobracket, ad_zero] at H
    unfold dCoCE21 dCE12 obs22
    linear_combination (norm := abel) H
  · ext x
    have H := congrArg (fun p => p.2.2) (hl (x,0,0))
    simp [hj] at H
    simp [dCoCE12, obs13]
    linear_combination (norm := abel) H


theorem second_mpr (δ : V →ₗ[ℚ] V ⊗[ℚ] V) (hd : IsLieBialgebra δ)
    (m n : V →ₗ[ℚ] V →ₗ[ℚ] V) (d e : V →ₗ[ℚ] V ⊗[ℚ] V) :
    (IsDef2Cocycle δ m d ∧
      (∀ x : V, n x x = 0) ∧
      (∀ x : V, tensorSwap (e x) = -e x) ∧
      (∀ x y z : V, dCE21 n x y z = -obs31 m x y z) ∧
      (∀ x y : V, dCoCE21 δ n x y + dCE12 e x y = -obs22 m d x y) ∧
      (dCoCE12 δ e = -obs13 d)) → IsSecondOrderDeformation δ m n d e := by
  rcases hd with ⟨hs,hj,hc⟩
  rintro ⟨⟨ha,hb,hk,hl,hm⟩,hna,hnb,hnk,hnl,hnm⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨x,a,b⟩
    have hxa := lie_skew x a
    have hxb := lie_skew x b
    have hma := alt_skew m ha x a
    simp only [trunc3Bracket, lie_self, ha, hna, add_zero, Prod.mk_eq_zero]
    refine ⟨trivial,?_,?_⟩
    · rw [← hxa]
      abel
    · rw [← hxb, hma]
      abel
  · rintro ⟨x,a,u⟩ ⟨y,b,v⟩ ⟨z,c,w⟩
    have H := hk x y z
    have H1 := hk a y z
    have H2 := hk x b z
    have H3 := hk x y c
    have N := hnk x y z
    unfold dCE21 at H H1 H2 H3 N
    unfold obs31 at N
    simp only [trunc3Bracket, Prod.mk_add_mk, Prod.mk_eq_zero]
    refine ⟨jac x y z, ?_, ?_⟩
    · simp only [lie_add]
      linear_combination (norm := abel) H + jac x y c + jac y z a + jac z x b
    · simp only [lie_add, map_add]
      linear_combination (norm := abel) N + H1 + H2 + H3 + jac x y w + jac y z u +
        jac z x v + jac a b z + jac a y c + jac x b c
  · rintro ⟨x,a,b⟩
    simp [trunc3Cobracket, hs, hb, hnb]
    constructor <;> abel
  · rintro ⟨x,a,b⟩
    have H := LinearMap.congr_fun hm x
    have K := LinearMap.congr_fun hm a
    have N := LinearMap.congr_fun hnm x
    simp [dCoCE12] at H K
    simp [dCoCE12, obs13] at N
    simp [hj]
    exact ⟨H, by linear_combination (norm := abel) K + N⟩
  · rintro ⟨x,a,u⟩ ⟨y,b,v⟩
    have H := hl x y
    have H1 := hl x b
    have H2 := hl a y
    have N := hnl x y
    unfold dCoCE21 dCE12 at H H1 H2 N
    unfold obs22 at N
    simp only [trunc3Bracket, trunc3Ad2, trunc3Cobracket, Prod.mk_sub_mk, Prod.mk.injEq, map_add]
    refine ⟨hc x y, ?_, ?_⟩
    · linear_combination (norm := abel) H + hc x b + hc a y
    · linear_combination (norm := abel) N + H1 + H2 + hc x v + hc a b + hc u y


theorem second (δ : V →ₗ[ℚ] V ⊗[ℚ] V) (hd : IsLieBialgebra δ)
    (m n : V →ₗ[ℚ] V →ₗ[ℚ] V) (d e : V →ₗ[ℚ] V ⊗[ℚ] V) :
    IsSecondOrderDeformation δ m n d e ↔
      IsDef2Cocycle δ m d ∧
      (∀ x : V, n x x = 0) ∧
      (∀ x : V, tensorSwap (e x) = -e x) ∧
      (∀ x y z : V, dCE21 n x y z = -obs31 m x y z) ∧
      (∀ x y : V, dCoCE21 δ n x y + dCE12 e x y = -obs22 m d x y) ∧
      (dCoCE12 δ e = -obs13 d) := ⟨second_mp δ hd m n d e, second_mpr δ hd m n d e⟩

end General
end OMA.Aux_mo_188293

namespace OMA.Aux_mo_188293
open OMA.S_mo_188293
open scoped TensorProduct
section General
variable {V : Type} [LieRing V] [LieAlgebra ℚ V]

noncomputable def F2 (f : V →ₗ[ℚ] V) : V ⊗[ℚ] V →ₗ[ℚ] V ⊗[ℚ] V :=
  f.rTensor V + f.lTensor V

noncomputable def F3 (f : V →ₗ[ℚ] V) : (V ⊗[ℚ] V) ⊗[ℚ] V →ₗ[ℚ] (V ⊗[ℚ] V) ⊗[ℚ] V :=
  (F2 f).rTensor V + f.lTensor (V ⊗[ℚ] V)

noncomputable def cycSum : (V ⊗[ℚ] V) ⊗[ℚ] V →ₗ[ℚ] (V ⊗[ℚ] V) ⊗[ℚ] V :=
  LinearMap.id + tensorCyc + tensorCyc.comp tensorCyc

theorem swap_F2 (f : V →ₗ[ℚ] V) (t : V ⊗[ℚ] V) :
    tensorSwap (F2 f t) = F2 f (tensorSwap t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [F2, tensorSwap, add_comm]
  | add a b ha hb => simp [ha,hb]

theorem cyc_F3 (f : V →ₗ[ℚ] V) (t : (V ⊗[ℚ] V) ⊗[ℚ] V) :
    tensorCyc (F3 f t) = F3 f (tensorCyc t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a z =>
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp [F3, F2, tensorCyc]
      abel
    | add a b ha hb => simp [TensorProduct.add_tmul, ha,hb]
  | add a b ha hb => simp [ha,hb]

theorem cycSum_F3 (f : V →ₗ[ℚ] V) (t : (V ⊗[ℚ] V) ⊗[ℚ] V) :
    cycSum (F3 f t) = F3 f (cycSum t) := by
  simp [cycSum, cyc_F3]

theorem tensor_diff (δ : V →ₗ[ℚ] V ⊗[ℚ] V) (f : V →ₗ[ℚ] V) (t : V ⊗[ℚ] V) :
    δ.rTensor V (F2 f t) - (dCoCE11 δ f).rTensor V t = F3 f (δ.rTensor V t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp [dCoCE11, F2, F3, TensorProduct.add_tmul]
    abel
  | add a b ha hb =>
    simp only [map_add]
    linear_combination (norm := abel) ha + hb

theorem ad_diff (f : V →ₗ[ℚ] V) (x : V) (t : V ⊗[ℚ] V) :
    ad2 (dCE11 f) x t =
      ad2 (lieBracketMap V) (f x) t + ad2 (lieBracketMap V) x (F2 f t) -
      F2 f (ad2 (lieBracketMap V) x t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y z =>
    simp [ad2, F2, dCE11, lieBracketMap, TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel
  | add a b ha hb =>
    simp only [map_add]
    linear_combination (norm := abel) ha + hb

theorem coboundary (δ : V →ₗ[ℚ] V ⊗[ℚ] V) (hd : IsLieBialgebra δ)
    (f : V →ₗ[ℚ] V) : IsDef2Cocycle δ (dCE11 f) (dCoCE11 δ f) := by
  rcases hd with ⟨hs,hj,hc⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x
    simp [dCE11]
    rw [← lie_skew (f x) x]
    abel
  · intro x
    change tensorSwap (δ (f x) - F2 f (δ x)) = -(δ (f x) - F2 f (δ x))
    rw [map_sub, swap_F2, hs, hs, map_neg]
    abel
  · intro x y z
    have H := congrArg f (jac x y z)
    simp [dCE21, dCE11, lie_add, lie_sub, map_add] at *
    linear_combination (norm := abel) jac (f x) y z + jac x (f y) z + jac x y (f z) - H
  · intro x y
    have H := hc (f x) y
    have K := hc x (f y)
    have L := congrArg (F2 f) (hc x y)
    change δ (dCE11 f x y) - ad2 (dCE11 f) x (δ y) + ad2 (dCE11 f) y (δ x) +
      ((δ (f ⁅x,y⁆) - F2 f (δ ⁅x,y⁆)) -
        ad2 (lieBracketMap V) x (δ (f y) - F2 f (δ y)) +
        ad2 (lieBracketMap V) y (δ (f x) - F2 f (δ x))) = 0
    rw [ad_diff, ad_diff]
    simp [dCE11, map_sub, map_add] at *
    linear_combination (norm := abel) H + K - L
  · ext x
    change cycSum (δ.rTensor V (dCoCE11 δ f x)) +
      cycSum ((dCoCE11 δ f).rTensor V (δ x)) = 0
    have H := LinearMap.congr_fun hj (f x)
    have K := LinearMap.congr_fun hj x
    change cycSum (δ.rTensor V (δ (f x))) = 0 at H
    change cycSum (δ.rTensor V (δ x)) = 0 at K
    have L := congrArg cycSum (tensor_diff δ f (δ x))
    rw [map_sub, cycSum_F3, K, map_zero] at L
    change cycSum (δ.rTensor V (δ (f x) - F2 f (δ x))) + _ = 0
    rw [map_sub, map_sub, H]
    linear_combination (norm := abel) -L

end General
end OMA.Aux_mo_188293

namespace OMA.Aux_mo_188293
open OMA.S_mo_188293
open scoped TensorProduct

section Borel

theorem coords (x : Borel2) : x = x.h • borelH + x.e • borelE := by
  rcases x with ⟨h,e⟩
  change Borel2.mk h e = Borel2.mk (h*1+e*0) (h*0+e*1)
  congr 1 <;> ring

theorem bh (x y : Borel2) : (⁅x,y⁆ : Borel2).h = 0 := rfl
theorem be (x y : Borel2) : (⁅x,y⁆ : Borel2).e = x.h*y.e-y.h*x.e := rfl
theorem br (x y : Borel2) : ⁅x,y⁆ = (x.h*y.e-y.h*x.e) • borelE := by
  change Borel2.mk 0 (x.h*y.e-y.h*x.e) =
    Borel2.mk ((x.h*y.e-y.h*x.e)*0) ((x.h*y.e-y.h*x.e)*1)
  simp

noncomputable def W : Borel2 ⊗[ℚ] Borel2 := borelH ⊗ₜ[ℚ] borelE - borelE ⊗ₜ[ℚ] borelH

theorem swapW : tensorSwap W = -W := by
  simp [W, tensorSwap]

def projH : Borel2 →ₗ[ℚ] ℚ where
  toFun := Borel2.h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def projE : Borel2 →ₗ[ℚ] ℚ where
  toFun := Borel2.e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def coordHE : Borel2 ⊗[ℚ] Borel2 →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap.comp (TensorProduct.map projH projE)

theorem coordW : coordHE W = 1 := by
  simp [coordHE, W, projH, projE, borelH, borelE]

theorem smulW_injective (a b : ℚ) (h : a • W = b • W) : a = b := by
  simpa [coordW] using congrArg coordHE h

theorem delta_apply (x : Borel2) : borelDelta x = x.e • W := rfl

theorem F2W (f : Borel2 →ₗ[ℚ] Borel2) :
    F2 f W = ((f borelH).h + (f borelE).e) • W := by
  simp only [F2, W, LinearMap.add_apply, map_sub, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  conv_lhs =>
    rw [coords (f borelH), coords (f borelE)]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]
  module

theorem adW (x : Borel2) : ad2 (lieBracketMap Borel2) x W = x.h • W := by
  change F2 (lieBracketMap Borel2 x) W = _
  rw [F2W]
  change (0 + (x.h*1-0*x.e)) • W = _
  simp

theorem cycW (x : Borel2) : cycSum (W ⊗ₜ[ℚ] x) = 0 := by
  rw [coords x]
  simp [W, cycSum, tensorCyc, TensorProduct.sub_tmul, TensorProduct.tmul_add]
  module

theorem delta_cojac (t : ℚ) : coJacobiMap (t • borelDelta) (t • borelDelta) = 0 := by
  let d := t • borelDelta
  ext x
  change cycSum (d.rTensor Borel2 (d x)) = 0
  have hd (x : Borel2) : d x = (t*x.e) • W := by
    simp [d, delta_apply, smul_smul]
  rw [hd, map_smul, map_smul]
  have hH : d borelH = 0 := by rw [hd]; change (t*0) • W = 0; simp
  have hE : d borelE = t • W := by rw [hd]; change (t*1) • W = _; simp
  have H : d.rTensor Borel2 W = -(t • (W ⊗ₜ[ℚ] borelH)) := by
    simp [W, hH, hE, ← TensorProduct.smul_tmul']
  rw [H, map_neg, map_smul, cycW]
  simp

theorem scaled_bialg (t : ℚ) : IsLieBialgebra (t • borelDelta) := by
  refine ⟨?_,delta_cojac t,?_⟩
  · intro x
    simp [delta_apply, swapW]
  · intro x y
    simp [delta_apply, be, adW, smul_smul]
    module

theorem skew_span (t : Borel2 ⊗[ℚ] Borel2) :
    ∃ a : ℚ, t - tensorSwap t = a • W := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul x y =>
    refine ⟨x.h*y.e-y.h*x.e, ?_⟩
    conv_lhs => rw [coords x, coords y]
    simp [W, tensorSwap, TensorProduct.add_tmul, TensorProduct.tmul_add,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    module
  | add a b ha hb =>
    obtain ⟨c,hc⟩ := ha
    obtain ⟨d,hd⟩ := hb
    exact ⟨c+d, by rw [map_add, add_smul, ← hc, ← hd]; abel⟩

theorem skew_coeff (t : Borel2 ⊗[ℚ] Borel2) (ht : tensorSwap t = -t) :
    ∃ a : ℚ, t = a • W := by
  obtain ⟨a,ha⟩ := skew_span t
  refine ⟨a/2,?_⟩
  rw [ht, sub_neg_eq_add] at ha
  have H := congrArg (fun z : Borel2 ⊗[ℚ] Borel2 => (1/2 : ℚ) • z) ha
  exact (by
    calc
      t = (1/2 : ℚ) • (t+t) := by module
      _ = (1/2 : ℚ) • (a • W) := H
      _ = (a/2) • W := by module)

theorem lin_basis {T : Type} [AddCommGroup T] [Module ℚ T]
    (f g : Borel2 →ₗ[ℚ] T) (hh : f borelH = g borelH) (he : f borelE = g borelE) : f = g := by
  ext x
  rw [coords x]
  simp [hh,he]

theorem bil_basis (m n : Borel2 →ₗ[ℚ] Borel2 →ₗ[ℚ] Borel2)
    (hm : ∀ x, m x x = 0) (hn : ∀ x, n x x = 0)
    (hh : m borelH borelE = n borelH borelE) : m = n := by
  apply lin_basis
  · apply lin_basis
    · rw [hm,hn]
    · exact hh
  · apply lin_basis
    · rw [alt_skew m hm, alt_skew n hn, hh]
    · rw [hm,hn]

def mkF (a b c d : ℚ) : Borel2 →ₗ[ℚ] Borel2 where
  toFun x := ⟨a*x.h+c*x.e,b*x.h+d*x.e⟩
  map_add' x y := by
    apply congrArg₂ Borel2.mk
    · change a*(x.h+y.h)+c*(x.e+y.e) = (a*x.h+c*x.e)+(a*y.h+c*y.e)
      ring
    · change b*(x.h+y.h)+d*(x.e+y.e) = (b*x.h+d*x.e)+(b*y.h+d*y.e)
      ring
  map_smul' r x := by
    apply congrArg₂ Borel2.mk
    · change a*(r*x.h)+c*(r*x.e) = r*(a*x.h+c*x.e)
      ring
    · change b*(r*x.h)+d*(r*x.e) = r*(b*x.h+d*x.e)
      ring

theorem ce_eval (f : Borel2 →ₗ[ℚ] Borel2) :
    dCE11 f borelH borelE = ⟨-(f borelE).h, (f borelH).h⟩ := by
  change ⁅f borelH,borelE⁆ + ⁅borelH,f borelE⁆ - f ⁅borelH,borelE⁆ = _
  have hb : ⁅borelH,borelE⁆ = borelE := by
    change Borel2.mk 0 (1*1-0*0) = Borel2.mk 0 1
    congr 1
    norm_num
  rw [hb]
  apply congrArg₂ Borel2.mk
  · change 0+0-(f borelE).h = -(f borelE).h
    ring
  · change (f borelH).h*1-0*(f borelH).e + (1*(f borelE).e-(f borelE).h*0) - (f borelE).e = _
    ring

theorem co_eval (f : Borel2 →ₗ[ℚ] Borel2) (x : Borel2) :
    dCoCE11 borelDelta f x =
      ((f x).e - x.e * ((f borelH).h + (f borelE).e)) • W := by
  change borelDelta (f x) - F2 f (borelDelta x) = _
  rw [delta_apply, delta_apply, map_smul, F2W]
  module

theorem scaled_cocycle : IsDef2Cocycle borelDelta 0 borelDelta := by
  have h := scaled_bialg 1
  simp at h
  rcases h with ⟨hs,hj,hc⟩
  refine ⟨by simp,hs,by simp [dCE21],?_,?_⟩
  · intro x y
    have H := hc x y
    simp [dCoCE21, dCE12, ad2]
    simp [ad2] at H
    linear_combination (norm := abel) H
  · simp [dCoCE12,hj]

theorem nontrivial : ¬ IsDef2Coboundary borelDelta 0 borelDelta := by
  rintro ⟨f,h,k⟩
  have he := LinearMap.congr_fun (LinearMap.congr_fun h borelH) borelE
  rw [ce_eval] at he
  have hh : (f borelH).h = 0 := by
    have H := congrArg Borel2.e he
    exact H.symm
  have H := LinearMap.congr_fun k borelE
  rw [co_eval, delta_apply] at H
  have H' := smulW_injective _ _ H
  change (1:ℚ) = (f borelE).e - 1 * ((f borelH).h + (f borelE).e) at H'
  rw [hh] at H'
  linarith

theorem classify (m : Borel2 →ₗ[ℚ] Borel2 →ₗ[ℚ] Borel2)
    (d : Borel2 →ₗ[ℚ] Borel2 ⊗[ℚ] Borel2) (hd : IsDef2Cocycle borelDelta m d) :
    ∃ (c : ℚ) (f : Borel2 →ₗ[ℚ] Borel2),
      m = dCE11 f ∧ d = c • borelDelta + dCoCE11 borelDelta f := by
  obtain ⟨a,ha⟩ := skew_coeff (d borelH) (hd.2.1 borelH)
  obtain ⟨b,hb⟩ := skew_coeff (d borelE) (hd.2.1 borelE)
  let v := m borelH borelE
  let f := mkF v.e a (-v.h) 0
  refine ⟨b+v.e,f,?_,?_⟩
  · apply bil_basis m (dCE11 f) hd.1
    · intro x
      simp [dCE11]
      rw [← lie_skew (f x) x]
      abel
    · rw [ce_eval]
      change v = ⟨-(v.e*0+(-v.h)*1),v.e*1+(-v.h)*0⟩
      cases v
      congr 1 <;> ring
  · apply lin_basis
    · rw [ha]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, co_eval, delta_apply, smul_smul]
      change a • W = ((b+v.e)*0) • W + ((a*1+0*0)-0*((v.e*1+(-v.h)*0)+(a*0+0*1))) • W
      module
    · rw [hb]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, co_eval, delta_apply, smul_smul]
      change b • W = ((b+v.e)*1) • W + ((a*0+0*1)-1*((v.e*1+(-v.h)*0)+(a*0+0*1))) • W
      module

end Borel
end OMA.Aux_mo_188293

open OMA.S_mo_188293 OMA.Aux_mo_188293 in
theorem OMA.solution : type_of% @OMA.S_mo_188293.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro V _ _ δ hd f
    have H := coboundary δ hd f
    exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2,H⟩
  · intro V _ _ δ hd
    exact ⟨first δ hd, gauge δ⟩
  · intro V _ _ δ hd
    exact second δ hd
  · refine ⟨?_,scaled_cocycle,nontrivial,?_,?_,?_,scaled_bialg,classify⟩
    · simpa using scaled_bialg 1
    · intro x y z
      simp [obs31]
    · intro x y
      simp [obs22,ad2]
    · simpa [obs13] using delta_cojac 1
