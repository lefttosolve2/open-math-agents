import OMAStatements.S_mo_511454

/-!
# Star closure of left coideal subalgebras

`KacCoideal.finite_kac_left_coideal` uses the faithful positive tracial Haar
functional of a finite-dimensional Kac algebra. The Hopf identities first
give a nondegenerate trace pairing on the coideal. The integral obtained
from that pairing is selfadjoint, and its comultiplication recovers the
coideal by slicing the first tensor factor.

Original question at https://mathoverflow.net/questions/511454.
-/

namespace KacCoideal

theorem reverse_multiplication {A : Type*} [Ring A] [StarRing A]
    (τ : A →+ ℂ) (tr : ∀ x y : A, τ (x * y) = τ (y * x))
    (faithful : ∀ x : A, τ (star x * x) = 0 → x = 0)
    {d q t : A} (hq : star q = q) (hqt : q * t = t * q)
    (hnorm : τ ((star d * d) * (q * q)) = τ ((d * star d) * (q * q)))
    (hd : d * q = t) : q * d = t := by
  have hqts : q * star t = star t * q := by
    have h := congrArg star hqt
    simpa only [star_mul, hq] using h.symm
  have hleft : τ (star (d * q) * (d * q)) = τ ((star d * d) * (q * q)) := by
    simp only [star_mul, hq]
    calc
      τ ((q * star d) * (d * q)) = τ (q * ((star d * d) * q)) := by
        congr 1
        simp only [mul_assoc]
      _ = τ (((star d * d) * q) * q) := tr _ _
      _ = τ ((star d * d) * (q * q)) := by rw [mul_assoc (star d * d)]
  have hright : τ (star (q * d) * (q * d)) = τ ((d * star d) * (q * q)) := by
    simp only [star_mul, hq]
    calc
      τ ((star d * q) * (q * d)) = τ (star d * ((q * q) * d)) := by
        congr 1
        simp only [mul_assoc]
      _ = τ (((q * q) * d) * star d) := tr _ _
      _ = τ ((q * q) * (d * star d)) := by rw [mul_assoc (q * q)]
      _ = τ ((d * star d) * (q * q)) := tr _ _
  have hcross₁ : τ (star (q * d) * t) = τ (star (d * q) * t) := by
    simp only [star_mul, hq]
    calc
      τ ((star d * q) * t) = τ (star d * (t * q)) := by rw [mul_assoc, hqt]
      _ = τ ((star d * t) * q) := by rw [mul_assoc]
      _ = τ (q * (star d * t)) := tr _ _
      _ = τ ((q * star d) * t) := by rw [mul_assoc]
  have hcross₂ : τ (star t * (q * d)) = τ (star t * (d * q)) := by
    calc
      τ (star t * (q * d)) = τ ((q * star t) * d) := by rw [hqts, mul_assoc]
      _ = τ (q * (star t * d)) := by rw [mul_assoc]
      _ = τ ((star t * d) * q) := tr _ _
      _ = τ (star t * (d * q)) := by rw [mul_assoc]
  apply sub_eq_zero.1
  apply faithful
  calc
    τ (star (q * d - t) * (q * d - t)) = τ (star (d * q - t) * (d * q - t)) := by
      simp only [star_sub, sub_mul, mul_sub, map_sub, hleft, hright, hnorm, hcross₁, hcross₂]
    _ = 0 := by rw [hd, sub_self, star_zero, zero_mul, map_zero]

open scoped TensorProduct
open Algebra.TensorProduct

section Slice

variable {H : Type*} [Ring H] [Algebra ℂ H]

noncomputable def leftEval (h : H →ₗ[ℂ] ℂ) : (H ⊗[ℂ] H) →ₗ[ℂ] H :=
  (TensorProduct.lid ℂ H).toLinearMap.comp (h.rTensor H)

@[simp] theorem leftEval_tmul (h : H →ₗ[ℂ] ℂ) (a b : H) :
    leftEval h (a ⊗ₜ[ℂ] b) = h a • b := by
  simp [leftEval]

noncomputable def tensorTrace (h : H →ₗ[ℂ] ℂ) : (H ⊗[ℂ] H) →ₗ[ℂ] ℂ :=
  h.comp (leftEval h)

@[simp] theorem tensorTrace_tmul (h : H →ₗ[ℂ] ℂ) (a b : H) :
    tensorTrace h (a ⊗ₜ[ℂ] b) = h a * h b := by
  simp [tensorTrace, smul_eq_mul]

theorem tensorTrace_trace (h : H →ₗ[ℂ] ℂ) (tr : ∀ x y : H, h (x*y) = h (y*x))
    (x y : H ⊗[ℂ] H) : tensorTrace h (x*y) = tensorTrace h (y*x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp only [tmul_mul_tmul, tensorTrace_tmul, tr a c, tr b d]
    | add y z hy hz => simp only [mul_add, add_mul, map_add, hy, hz]
  | add u v hu hv => simp only [add_mul, mul_add, map_add, hu, hv]

theorem tensorTrace_mul_right (h : H →ₗ[ℂ] ℂ) (z : H ⊗[ℂ] H) (b : H) :
    tensorTrace h (z * ((1 : H) ⊗ₜ[ℂ] b)) = h (leftEval h z * b) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a c => simp [tmul_mul_tmul, smul_mul_assoc, smul_eq_mul]
  | add z w hz hw => simp only [add_mul, map_add, hz, hw]

theorem leftEval_mul_right (h : H →ₗ[ℂ] ℂ) (b : H) (z : H ⊗[ℂ] H) :
    leftEval h (((1 : H) ⊗ₜ[ℂ] b) * z) = b * leftEval h z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a c => simp [tmul_mul_tmul, mul_smul_comm]
  | add z w hz hw => simp only [mul_add, map_add, hz, hw]

noncomputable def rightEval (h : H →ₗ[ℂ] ℂ) : (H ⊗[ℂ] H) →ₗ[ℂ] H :=
  (TensorProduct.rid ℂ H).toLinearMap.comp (h.lTensor H)

@[simp] theorem rightEval_tmul (h : H →ₗ[ℂ] ℂ) (a b : H) :
    rightEval h (a ⊗ₜ[ℂ] b) = h b • a := by
  simp [rightEval]

theorem tensorTrace_mul_left (h : H →ₗ[ℂ] ℂ) (a : H) (z : H ⊗[ℂ] H) :
    tensorTrace h (((a ⊗ₜ[ℂ] (1 : H))) * z) = h (a * rightEval h z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [tmul_mul_tmul, mul_smul_comm, smul_eq_mul, mul_comm]
  | add z w hz hw => simp only [mul_add, map_add, hz, hw]

def tracePair (h : H →ₗ[ℂ] ℂ) (a : H) : H →ₗ[ℂ] ℂ := h.comp ((LinearMap.mul ℂ H).flip a)

@[simp] theorem tracePair_apply (h : H →ₗ[ℂ] ℂ) (a x : H) : tracePair h a x = h (x*a) := rfl

theorem tensorTrace_mul_tmul (h : H →ₗ[ℂ] ℂ) (a y : H) (z : H ⊗[ℂ] H) :
    tensorTrace h (z * (a ⊗ₜ[ℂ] y)) = h (leftEval (tracePair h a) z * y) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x b => simp [tmul_mul_tmul, smul_mul_assoc, smul_eq_mul]
  | add u v hu hv => simp only [add_mul, map_add, hu, hv]

end Slice

section Hopf

variable {H : Type*} [Ring H] [HopfAlgebra ℂ H] [StarRing H] [StarModule ℂ H]

private abbrev comultiplication {H : Type*} [Ring H] [HopfAlgebra ℂ H] :=
  Bialgebra.comulAlgHom ℂ H

private abbrev counitMap {H : Type*} [Ring H] [HopfAlgebra ℂ H] :=
  Bialgebra.counitAlgHom ℂ H

private abbrev antipodeMap {H : Type*} [Ring H] [HopfAlgebra ℂ H] :=
  HopfAlgebra.antipode ℂ (A := H)

private abbrev comultiplicationLinear {H : Type*} [Ring H] [HopfAlgebra ℂ H] :=
  Coalgebra.comul (R := ℂ) (A := H)

theorem trace_comul_mul_right (h : H →ₗ[ℂ] ℂ)
    (haar : ∀ a : H, leftEval h (comultiplication a) = h a • (1 : H)) (a b : H) :
    tensorTrace h ((comultiplication a) * ((1 : H) ⊗ₜ[ℂ] b)) = h a * h b := by
  rw [tensorTrace_mul_right, haar]
  simp [smul_mul_assoc, smul_eq_mul]

theorem counit_leftEval (e : H) : leftEval (counitMap (H := H)).toLinearMap (comultiplication e) = e := by
  unfold leftEval
  change (TensorProduct.lid ℂ H) ((Coalgebra.counit (R := ℂ) (A := H)).rTensor H
      (Coalgebra.comul (R := ℂ) e)) = e
  rw [Coalgebra.rTensor_counit_comul]
  simp

theorem counit_rightEval (e : H) : rightEval (counitMap (H := H)).toLinearMap (comultiplication e) = e := by
  unfold rightEval
  change (TensorProduct.rid ℂ H) ((Coalgebra.counit (R := ℂ) (A := H)).lTensor H
      (Coalgebra.comul (R := ℂ) e)) = e
  rw [Coalgebra.lTensor_counit_comul]
  simp

theorem counit_leftEval_func (f : H →ₗ[ℂ] ℂ) (z : H ⊗[ℂ] H) :
    counitMap (leftEval f z) = f (rightEval (counitMap (H := H)).toLinearMap z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [smul_eq_mul, mul_comm]
  | add u v hu hv => simp only [map_add, hu, hv]

theorem selfadjoint_integral
    (h : H →ₗ[ℂ] ℂ) (tr : ∀ x y : H, h (x*y) = h (y*x))
    (haar : ∀ a : H, leftEval h (comultiplication a) = h a • (1 : H))
    (hermitian : ∀ a : H, h (star a) = star (h a))
    (faithful : ∀ a : H, h (star a * a) = 0 → a = 0)
    (tensorFaithful : ∀ z : H ⊗[ℂ] H, tensorTrace h (star z * z) = 0 → z = 0)
    (starComul : ∀ a : H, comultiplication (star a) = star (comultiplication a))
    {e : H} (he : h e = 1)
    (heIntegral : (comultiplication e) * ((1 : H) ⊗ₜ[ℂ] e) = e ⊗ₜ[ℂ] e) : star e = e := by
  let b := e * star e
  let q := (1 : H) ⊗ₜ[ℂ] b
  let d := comultiplication e
  let t := e ⊗ₜ[ℂ] b
  have hq : star q = q := by simp [q, b, TensorProduct.star_tmul, star_mul]
  have hqt : q*t = t*q := by simp [q, t, tmul_mul_tmul]
  have hd : d*q = t := by
    have hh := congrArg (fun w : H ⊗[ℂ] H => w * ((1 : H) ⊗ₜ[ℂ] star e)) heIntegral
    simpa only [d, q, t, b, mul_assoc, tmul_mul_tmul, one_mul, mul_one] using hh
  have hnorm : tensorTrace h ((star d * d) * (q*q)) =
      tensorTrace h ((d * star d) * (q*q)) := by
    simp only [d, q, ← starComul, ← map_mul, tmul_mul_tmul, one_mul,
      trace_comul_mul_right h haar, tr (star e) e]
  have hr := reverse_multiplication (tensorTrace h).toAddMonoidHom
    (tensorTrace_trace h tr) tensorFaithful hq hqt hnorm hd
  have hbe : b*e = counitMap e • b := by
    have hh := congrArg (leftEval (counitMap (H := H)).toLinearMap) hr
    simpa only [q, d, t, leftEval_mul_right, counit_leftEval, leftEval_tmul,
      AlgHom.toLinearMap_apply] using hh
  let r := e - counitMap e • (1 : H)
  have hbr : b*r = 0 := by
    change b * (e - counitMap e • (1 : H)) = 0
    rw [mul_sub, mul_smul_comm, mul_one, hbe, sub_self]
  have hz : star e * r = 0 := by
    apply faithful
    have hh : e * (star e * r) = 0 := by rw [← mul_assoc]; exact hbr
    simp only [star_mul, star_star, mul_assoc, hh, mul_zero, map_zero]
  have h₁ : star e * e = counitMap e • star e := by
    change star e * (e - counitMap e • (1 : H)) = 0 at hz
    rw [mul_sub, mul_smul_comm, mul_one] at hz
    exact sub_eq_zero.mp hz
  have h₂ : star e * e = star (counitMap e) • e := by
    simpa only [star_mul, star_star, star_smul] using congrArg star h₁
  have hs : h (star e * e) = star (counitMap e) := by rw [h₂, map_smul, he, smul_eq_mul, mul_one]
  have hre : star (counitMap e) = counitMap e := by
    have hh := hermitian (star e * e)
    simpa only [star_mul, star_star, hs] using hh
  have hne : counitMap e ≠ 0 := by
    intro hzero
    have hh : h (star e * e) = 0 := by simp [hs, hzero]
    have hezero := faithful e hh
    simp [hezero] at he
  apply smul_right_injective H hne
  exact h₁.symm.trans (hre ▸ h₂)

theorem integral_of_nondegenerate [FiniteDimensional ℂ H] (K : Subalgebra ℂ H)
    (h : H →ₗ[ℂ] ℂ)
    (nondegenerate : ∀ x ∈ K, (∀ y ∈ K, h (y*x) = 0) → x = 0) :
    ∃ e ∈ K, h e = 1 ∧ ∀ k ∈ K, k*e = counitMap k • e := by
  let B : K →ₗ[ℂ] Module.Dual ℂ K := LinearMap.mk₂ ℂ
    (fun x y : K => h ((y : H) * (x : H)))
    (by intro; simp [mul_add]) (by intro; simp [mul_smul_comm])
    (by intro; simp [add_mul]) (by intro; simp [smul_mul_assoc])
  have hB (x y : K) : B x y = h ((y : H) * (x : H)) := rfl
  have hzero (x : K) (hx : B x = 0) : x = 0 := by
    apply Subtype.ext
    change (x : H) = 0
    apply nondegenerate x x.property
    intro y hy
    have hh := LinearMap.congr_fun hx (⟨y, hy⟩ : K)
    simpa only [hB, LinearMap.zero_apply] using hh
  have hinj : Function.Injective B := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, hxy, sub_self]
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℂ) (V := K)).symm).mp hinj
  obtain ⟨e, he⟩ := hsurj ((counitMap (H := H)).toLinearMap.comp K.val.toLinearMap)
  have heval (y : H) (hy : y ∈ K) : h (y * (e : H)) = counitMap y := by
    have hh := LinearMap.congr_fun he (⟨y, hy⟩ : K)
    simpa only [hB, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      Subalgebra.val_apply] using hh
  refine ⟨e, e.property, ?_, ?_⟩
  · simpa only [one_mul, map_one] using heval (1 : H) K.one_mem
  · intro k hk
    apply sub_eq_zero.mp
    apply nondegenerate _ (K.sub_mem (K.mul_mem hk e.property) (K.smul_mem e.property _))
    intro y hy
    rw [mul_sub, mul_smul_comm, map_sub, map_smul, ← mul_assoc, heval (y*k) (K.mul_mem hy hk),
      heval y hy, map_mul, smul_eq_mul, mul_comm (counitMap y), sub_self]

theorem comul_right_integral (K : Subalgebra ℂ H) {e : H}
    (kIntegral : ∀ k ∈ K, k*e = counitMap k • e)
    (heCoideal : comultiplication e ∈ Set.range (Algebra.TensorProduct.map (AlgHom.id ℂ H) K.val)) :
    (comultiplication e) * ((1 : H) ⊗ₜ[ℂ] e) = e ⊗ₜ[ℂ] e := by
  let m : (H ⊗[ℂ] K) →ₐ[ℂ] (H ⊗[ℂ] H) := Algebra.TensorProduct.map (AlgHom.id ℂ H) K.val
  have h (z : H ⊗[ℂ] K) :
      m z * ((1 : H) ⊗ₜ[ℂ] e) = rightEval (counitMap (H := H)).toLinearMap (m z) ⊗ₜ[ℂ] e := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a k =>
      change (a ⊗ₜ[ℂ] (k : H)) * ((1 : H) ⊗ₜ[ℂ] e) =
        rightEval (counitMap (H := H)).toLinearMap (a ⊗ₜ[ℂ] (k : H)) ⊗ₜ[ℂ] e
      rw [tmul_mul_tmul, mul_one, rightEval_tmul, AlgHom.toLinearMap_apply,
        kIntegral k k.property, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add u v hu hv => simp only [map_add, add_mul, TensorProduct.add_tmul, hu, hv]
  obtain ⟨z, hz⟩ := heCoideal
  have hh := h z
  change m z = comultiplication e at hz
  rw [hz, counit_rightEval] at hh
  exact hh

noncomputable def cancelFirst : (H ⊗[ℂ] H) →ₗ[ℂ] (H ⊗[ℂ] H) :=
  ((LinearMap.mul' ℂ H).comp ((antipodeMap (H := H)).rTensor H)).rTensor H ∘ₗ
    (TensorProduct.assoc ℂ H H H).symm.toLinearMap ∘ₗ (comultiplicationLinear (H := H)).lTensor H

@[simp] theorem cancelFirst_tmul (a b : H) :
    cancelFirst (a ⊗ₜ[ℂ] b) = (antipodeMap a ⊗ₜ[ℂ] (1 : H)) * comultiplication b := by
  unfold cancelFirst
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
  change ((LinearMap.mul' ℂ H).comp ((antipodeMap (H := H)).rTensor H)).rTensor H
      ((TensorProduct.assoc ℂ H H H).symm (a ⊗ₜ[ℂ] (comultiplication b))) = _
  generalize comultiplication b = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [tmul_mul_tmul]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, mul_add, hx, hy]

@[simp] theorem cancelFirst_comul (k : H) : cancelFirst (comultiplication k) = (1 : H) ⊗ₜ[ℂ] k := by
  let L := (LinearMap.mul' ℂ H).comp ((antipodeMap (H := H)).rTensor H)
  change L.rTensor H ((TensorProduct.assoc ℂ H H H).symm ((comultiplicationLinear (H := H)).lTensor H (comultiplicationLinear k))) = _
  rw [Coalgebra.coassoc_symm_apply, ← LinearMap.rTensor_comp_apply]
  have hL : L ∘ₗ comultiplicationLinear = (Algebra.linearMap ℂ H) ∘ₗ (Coalgebra.counit (R := ℂ) (A := H)) :=
    LinearMap.ext fun x => HopfAlgebra.mul_antipode_rTensor_comul_apply x
  rw [hL, LinearMap.rTensor_comp_apply, Coalgebra.rTensor_counit_comul, LinearMap.rTensor_tmul]
  simp

theorem integral_slice_identity (K : Subalgebra ℂ H) {e k : H}
    (kIntegral : ∀ y ∈ K, y*e = counitMap y • e)
    (hkCoideal : comultiplication k ∈ Set.range (Algebra.TensorProduct.map (AlgHom.id ℂ H) K.val)) :
    ((1 : H) ⊗ₜ[ℂ] k) * comultiplication e = (antipodeMap k ⊗ₜ[ℂ] (1 : H)) * comultiplication e := by
  let m : (H ⊗[ℂ] K) →ₐ[ℂ] (H ⊗[ℂ] H) := Algebra.TensorProduct.map (AlgHom.id ℂ H) K.val
  have h (z : H ⊗[ℂ] K) : cancelFirst (m z) * comultiplication e =
      (antipodeMap (rightEval (counitMap (H := H)).toLinearMap (m z)) ⊗ₜ[ℂ] (1 : H)) * comultiplication e := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a y =>
      change cancelFirst (a ⊗ₜ[ℂ] (y : H)) * comultiplication e =
        (antipodeMap (rightEval (counitMap (H := H)).toLinearMap (a ⊗ₜ[ℂ] (y : H))) ⊗ₜ[ℂ] (1 : H)) * comultiplication e
      rw [cancelFirst_tmul, mul_assoc, ← map_mul, kIntegral y y.property]
      simp only [rightEval_tmul, AlgHom.toLinearMap_apply, map_smul, mul_smul_comm]
      rw [← TensorProduct.smul_tmul' (counitMap (y : H)) (antipodeMap a) (1 : H), smul_mul_assoc]
    | add x y hx hy => simp only [map_add, add_mul, TensorProduct.add_tmul, hx, hy]
  obtain ⟨z, hz⟩ := hkCoideal
  have hh := h z
  change m z = comultiplication k at hz
  rwa [hz, cancelFirst_comul, counit_rightEval] at hh

theorem leftEval_star (h : H →ₗ[ℂ] ℂ) (hermitian : ∀ a : H, h (star a) = star (h a))
    (z : H ⊗[ℂ] H) : leftEval h (star z) = star (leftEval h z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [TensorProduct.star_tmul, hermitian, star_smul]
  | add x y hx hy => simp only [star_add, map_add, hx, hy]

theorem slice_mul_first_mem (K : Subalgebra ℂ H) (h : H →ₗ[ℂ] ℂ)
    {z : H ⊗[ℂ] H} (hz : z ∈ Set.range (Algebra.TensorProduct.map (AlgHom.id ℂ H) K.val))
    (a : H) : leftEval h (z * (a ⊗ₜ[ℂ] (1 : H))) ∈ K := by
  obtain ⟨t, rfl⟩ := hz
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    change leftEval h ((x ⊗ₜ[ℂ] (y : H)) * (a ⊗ₜ[ℂ] (1 : H))) ∈ K
    rw [tmul_mul_tmul, mul_one, leftEval_tmul]
    exact K.smul_mem y.property _
  | add x y hx hy =>
    simp only [map_add, add_mul]
    exact K.add_mem hx hy

theorem star_mem_under_trace [FiniteDimensional ℂ H] (K : Subalgebra ℂ H)
    (coideal : ∀ k ∈ K, comultiplication k ∈ Set.range (Algebra.TensorProduct.map (AlgHom.id ℂ H) K.val))
    (h : H →ₗ[ℂ] ℂ) (tr : ∀ x y : H, h (x*y) = h (y*x))
    (haar : ∀ a : H, leftEval h (comultiplication a) = h a • (1 : H))
    (hermitian : ∀ a : H, h (star a) = star (h a))
    (faithful : ∀ a : H, h (star a * a) = 0 → a = 0)
    (tensorFaithful : ∀ z : H ⊗[ℂ] H, tensorTrace h (star z * z) = 0 → z = 0)
    (starComul : ∀ a : H, comultiplication (star a) = star (comultiplication a))
    (nondegenerate : ∀ x ∈ K, (∀ y ∈ K, h (y*x) = 0) → x = 0) :
    ∀ k ∈ K, star k ∈ K := by
  obtain ⟨e, heK, h₁, hIntegral⟩ := integral_of_nondegenerate K h nondegenerate
  have heCo := coideal e heK
  have hestar := selfadjoint_integral h tr haar hermitian faithful tensorFaithful starComul h₁
    (comul_right_integral K hIntegral heCo)
  intro k hk
  have hslice := congrArg (leftEval h) (integral_slice_identity K hIntegral (coideal k hk))
  rw [leftEval_mul_right, haar, h₁, one_smul, mul_one] at hslice
  rw [hslice, ← leftEval_star h hermitian, star_mul, ← starComul, hestar,
    TensorProduct.star_tmul, star_one]
  exact slice_mul_first_mem K h heCo _

theorem trace_pairing_tmul_zero (K : Subalgebra ℂ H)
    (h : H →ₗ[ℂ] ℂ) (tr : ∀ x y : H, h (x*y) = h (y*x))
    (haarRight : ∀ a : H, rightEval h (comultiplication a) = h a • (1 : H))
    {x y : H} (hx : ∀ k ∈ K, h (k*x) = 0)
    (hy : comultiplication y ∈ Set.range (Algebra.TensorProduct.map (AlgHom.id ℂ H) K.val)) (a : H) :
    tensorTrace h ((comultiplication x) * (a ⊗ₜ[ℂ] y)) = 0 := by
  have hzero (b : H) (k : K) :
      tensorTrace h ((comultiplication x) * (((b ⊗ₜ[ℂ] (1 : H))) * comultiplication (k : H))) = 0 := by
    rw [tensorTrace_trace h tr (comultiplication x), mul_assoc, ← map_mul, tensorTrace_mul_left, haarRight,
      hx k k.property, zero_smul, mul_zero, map_zero]
  obtain ⟨z, hz⟩ := hy
  obtain ⟨n, f, g, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  have hrep : comultiplication y = ∑ i : Fin n, f i ⊗ₜ[ℂ] (g i : H) := by
    simpa only [map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.val_apply]
      using hz.symm
  have hsum : (1 : H) ⊗ₜ[ℂ] y = ∑ i : Fin n, (antipodeMap (f i) ⊗ₜ[ℂ] (1 : H)) * comultiplication (g i : H) := by
    have hh := congrArg cancelFirst hrep
    simpa only [cancelFirst_comul, map_sum, cancelFirst_tmul] using hh
  calc
    tensorTrace h ((comultiplication x) * (a ⊗ₜ[ℂ] y)) =
        tensorTrace h ((comultiplication x) * ((a ⊗ₜ[ℂ] (1 : H)) * ((1 : H) ⊗ₜ[ℂ] y))) := by
      rw [tmul_mul_tmul, mul_one, one_mul]
    _ = ∑ i : Fin n, tensorTrace h ((comultiplication x) *
        ((a ⊗ₜ[ℂ] (1 : H)) * ((antipodeMap (f i) ⊗ₜ[ℂ] (1 : H)) * comultiplication (g i : H)))) := by
      simp only [hsum, Finset.mul_sum, map_sum]
    _ = 0 := Finset.sum_eq_zero fun i _ => by
      rw [← mul_assoc (a ⊗ₜ[ℂ] (1 : H)), tmul_mul_tmul, one_mul]
      exact hzero (a * antipodeMap (f i)) (g i)

theorem pairing_nondegenerate (K : Subalgebra ℂ H)
    (coideal : ∀ k ∈ K, comultiplication k ∈ Set.range (Algebra.TensorProduct.map (AlgHom.id ℂ H) K.val))
    (h : H →ₗ[ℂ] ℂ) (tr : ∀ x y : H, h (x*y) = h (y*x))
    (haarRight : ∀ a : H, rightEval h (comultiplication a) = h a • (1 : H))
    (faithful : ∀ a : H, h (star a * a) = 0 → a = 0)
    (detectsCounit : ∀ z : H, (∀ n : ℕ, h (z^(n+1)) = 0) → counitMap z = 0) :
    ∀ x ∈ K, (∀ y ∈ K, h (y*x) = 0) → x = 0 := by
  intro x hxK hx
  let f := tracePair h (star x)
  let z := leftEval f (comultiplication x)
  have hzK : z ∈ K := by
    simpa only [z, ← Algebra.TensorProduct.one_def, mul_one] using
      slice_mul_first_mem K f (coideal x hxK) (1 : H)
  have hz (y : H) (hy : y ∈ K) : h (y*z) = 0 := by
    rw [tr y z]
    exact (tensorTrace_mul_tmul h (star x) y (comultiplication x)).symm.trans
      (trace_pairing_tmul_zero K h tr haarRight hx (coideal y hy) (star x))
  have hpowers (n : ℕ) : h (z^(n+1)) = 0 := by
    rw [pow_succ]
    exact hz _ (K.pow_mem hzK n)
  have he := detectsCounit z hpowers
  apply faithful
  have htrace : counitMap z = h (x * star x) := by
    change counitMap (leftEval f (comultiplication x)) = _
    rw [counit_leftEval_func, counit_rightEval]
    rfl
  rw [tr (star x) x, ← htrace, he]

theorem left_coideal_star_closed [FiniteDimensional ℂ H] (K : Subalgebra ℂ H)
    (coideal : ∀ k ∈ K, comultiplication k ∈ Set.range (Algebra.TensorProduct.map (AlgHom.id ℂ H) K.val))
    (h : H →ₗ[ℂ] ℂ) (tr : ∀ x y : H, h (x*y) = h (y*x))
    (haarLeft : ∀ a : H, leftEval h (comultiplication a) = h a • (1 : H))
    (haarRight : ∀ a : H, rightEval h (comultiplication a) = h a • (1 : H))
    (hermitian : ∀ a : H, h (star a) = star (h a))
    (faithful : ∀ a : H, h (star a * a) = 0 → a = 0)
    (tensorFaithful : ∀ z : H ⊗[ℂ] H, tensorTrace h (star z * z) = 0 → z = 0)
    (starComul : ∀ a : H, comultiplication (star a) = star (comultiplication a))
    (detectsCounit : ∀ z : H, (∀ n : ℕ, h (z^(n+1)) = 0) → counitMap z = 0) :
    ∀ k ∈ K, star k ∈ K :=
  star_mem_under_trace K coideal h tr haarLeft hermitian faithful tensorFaithful starComul
    (pairing_nondegenerate K coideal h tr haarRight faithful detectsCounit)

open Polynomial in
theorem polynomial_spectral_cut [FiniteDimensional ℂ H] (z : H) :
    ∃ (p : ℂ[X]) (n : ℕ), p.coeff 0 = 0 ∧
      aeval z p * aeval z p = aeval z p ∧
      z^n * (1 - aeval z p) = 0 ∧
      ∀ χ : H →ₐ[ℂ] ℂ, χ z ≠ 0 → χ (aeval z p) = 1 := by
  let m := minpoly ℂ z
  let n := m.natTrailingDegree
  have hmne : m ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite ℂ z)
  have hmin : aeval z m = 0 := minpoly.aeval ℂ z
  obtain ⟨q, hq⟩ : (X : ℂ[X])^n ∣ m :=
    X_pow_dvd_iff.2 fun j hj => coeff_eq_zero_of_lt_natTrailingDegree hj
  have hq₀ : q.coeff 0 ≠ 0 := by
    have hcoeff : m.coeff n ≠ 0 := coeff_natTrailingDegree_ne_zero.2 hmne
    have hcoeff' : (X^n*q).coeff n = q.coeff 0 := by
      simpa only [zero_add] using (coeff_X_pow_mul q n 0)
    rw [hq, hcoeff'] at hcoeff
    exact hcoeff
  have hcoprime : IsCoprime (X : ℂ[X]) q := by
    refine ⟨-(C (q.coeff 0)⁻¹ * q.divX), C (q.coeff 0)⁻¹, ?_⟩
    calc
      _ = C (q.coeff 0)⁻¹ * (q - X * q.divX) := by ring
      _ = C (q.coeff 0)⁻¹ * C (q.coeff 0) := by
        congr 1
        linear_combination -(X_mul_divX_add q)
      _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hq₀, C_1]
  obtain ⟨u, v, huv⟩ := (hcoprime.pow_left : IsCoprime (X^(n+1)) q)
  let p : ℂ[X] := u * X^(n+1)
  have hbezout : p + v*q = 1 := huv
  have hpoly : X^n * (1-p) = v*m := by
    rw [hq]
    linear_combination -(X^n) * hbezout
  have hpow : aeval z (X^n * (1-p)) = 0 := by rw [hpoly, map_mul, hmin, mul_zero]
  have hp : p*(1-p) = (u*X)*(X^n*(1-p)) := by simp only [p, pow_succ]; ring
  have hid : aeval z (p*(1-p)) = 0 := by rw [hp, map_mul, hpow, mul_zero]
  refine ⟨p, n, ?_, ?_, ?_, ?_⟩
  · change (u*X^(n+1)).coeff 0 = 0
    rw [mul_coeff_zero]
    simp [coeff_X_pow]
  · rw [map_mul, map_sub, map_one, mul_sub, mul_one, sub_eq_zero] at hid
    exact hid.symm
  · simpa only [map_mul, map_pow, aeval_X, map_sub, map_one] using hpow
  · intro χ hχ
    have hχmin : aeval (χ z) m = 0 := by
      simpa only [aeval_algHom_apply, map_zero] using congrArg χ hmin
    have hχq : aeval (χ z) q = 0 := by
      rw [hq, map_mul, map_pow, aeval_X] at hχmin
      exact (mul_eq_zero.mp hχmin).resolve_left (pow_ne_zero _ hχ)
    rw [← aeval_algHom_apply]
    have hh := congrArg (aeval (χ z)) hbezout
    simpa only [map_add, map_mul, hχq, mul_zero, add_zero, map_one] using hh

open Polynomial in
theorem moments_detect_counit [FiniteDimensional ℂ H]
    (h : H →ₗ[ℂ] ℂ) (idempotentTrace : ∀ d : H, d*d = d → h d = 0 → d = 0)
    (z : H) (powers : ∀ n : ℕ, h (z^(n+1)) = 0) : counitMap z = 0 := by
  by_contra hz
  obtain ⟨p, n, hp₀, hpIdem, _, hε⟩ := polynomial_spectral_cut z
  have hpoly (q : ℂ[X]) : h (z * aeval z q) = 0 := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, mul_add, hp, hq, add_zero]
    | monomial j c =>
      rw [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, ← pow_succ', map_smul, powers, smul_zero]
  have hpd : h (aeval z p) = 0 := by
    obtain ⟨q, rfl⟩ := X_dvd_iff.2 hp₀
    simpa only [map_mul, aeval_X] using hpoly q
  have he := idempotentTrace _ hpIdem hpd
  have hh := hε (counitMap) hz
  rw [he, map_zero] at hh
  exact zero_ne_one hh

theorem selfadjoint_power_cancel (h : H →ₗ[ℂ] ℂ)
    (faithful : ∀ a : H, h (star a * a) = 0 → a = 0)
    {b w : H} (hb : star b = b) (n : ℕ) (hw : b^n*w = 0) : b*w = 0 := by
  have hhalf (m : ℕ) (hm : b^(m+m)*w = 0) : b^m*w = 0 := by
    apply faithful
    simp only [star_mul, star_pow, hb, mul_assoc]
    simpa only [pow_add, mul_assoc, mul_zero, map_zero] using congrArg (fun a => h (star w*a)) hm
  have hw₂ (m : ℕ) : b^(2^m)*w = 0 → b*w = 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro hh
      rw [pow_succ, Nat.mul_two] at hh
      exact ih (hhalf _ hh)
  apply hw₂ n
  have hn (m : ℕ) : m ≤ 2^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      have hp : 0 < (2 : ℕ)^m := by positivity
      omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hn n)
  rw [hk, add_comm n k, pow_add, mul_assoc, hw, mul_zero]

open Polynomial in
theorem idempotent_trace_detects [FiniteDimensional ℂ H]
    (h : H →ₗ[ℂ] ℂ) (tr : ∀ x y : H, h (x*y) = h (y*x))
    (faithful : ∀ a : H, h (star a * a) = 0 → a = 0)
    {e : H} (hid : e*e = e) (he : h e = 0) : e = 0 := by
  let b := e * star e
  have hb : star b = b := by simp [b, star_mul]
  obtain ⟨q, n, hq₀, _, hqann, _⟩ := polynomial_spectral_cut b
  let p := aeval b q
  have hbann : b*(1-p) = 0 := selfadjoint_power_cancel h faithful hb n hqann
  have hbp : b*p = b := by
    rw [mul_sub, mul_one, sub_eq_zero] at hbann
    exact hbann.symm
  obtain ⟨s, hs⟩ := X_dvd_iff.2 hq₀
  have hpb : p = b * aeval b s := by simp only [p, hs, map_mul, aeval_X]
  have hpb' : p = aeval b s * b := by
    have hh := congrArg (aeval b) (mul_comm (X : ℂ[X]) s)
    simpa only [p, hs, map_mul, aeval_X] using hh
  have hpbStar : star p * b = b := by
    simpa only [star_mul, hb] using congrArg star hbp
  have hps : star p = p := by
    have h₁ : star p*p = p := by
      calc
        star p*p = star p*(b*aeval b s) := by rw [← hpb]
        _ = p := by rw [← mul_assoc, hpbStar, ← hpb]
    have h₂ : star p*p = star p := by
      have hh : star p = star (aeval b s)*b := by rw [hpb, star_mul, hb]
      calc
        star p*p = (star (aeval b s)*b)*p := by rw [← hh]
        _ = star (b*aeval b s) := by rw [mul_assoc, hbp, star_mul, hb]
        _ = star p := by rw [← hpb]
    exact h₂.symm.trans h₁
  have hep : e*p = p := by
    have hb' : e*b = b := by change e*(e*star e) = e*star e; rw [← mul_assoc, hid]
    calc
      e*p = e*(b*aeval b s) := by rw [← hpb]
      _ = p := by rw [← mul_assoc, hb', ← hpb]
  have hStar : star e*(1-p) = 0 := by
    apply faithful
    have hh : star (star e*(1-p)) * (star e*(1-p)) = 0 := calc
      star (star e*(1-p)) * (star e*(1-p)) = star (1-p) * (b*(1-p)) := by
        simp only [star_mul, star_star, b, mul_assoc]
      _ = 0 := by rw [hbann, mul_zero]
    rw [hh, map_zero]
  have hpe : p*e = e := by
    have hh := congrArg star hStar
    have hzero : (1-p)*e = 0 := by simpa only [star_mul, star_sub, star_one, hps, star_star,
      star_zero] using hh
    rw [sub_mul, one_mul, sub_eq_zero] at hzero
    exact hzero.symm
  have htrace : h p = 0 := by rw [← hep, tr e p, hpe, he]
  have hnorm : h (star p*p) = 0 := by
    have hpp : p*p = p := calc
      p*p = p*(e*p) := by rw [hep]
      _ = (p*e)*p := by rw [mul_assoc]
      _ = p := by rw [hpe, hep]
    rw [hps, hpp, htrace]
  have hp0 := faithful p hnorm
  rw [hp0, zero_mul] at hpe
  exact hpe.symm

theorem tensorTrace_faithful (h : H →ₗ[ℂ] ℂ)
    (hermitian : ∀ a : H, h (star a) = star (h a))
    (positive : ∀ a : H, 0 ≤ (h (star a * a)).re)
    (faithful : ∀ a : H, h (star a * a) = 0 → a = 0)
    (z : H ⊗[ℂ] H) (hz : tensorTrace h (star z * z) = 0) : z = 0 := by
  letI : InnerProductSpace.Core ℂ H :=
    { inner := fun x y => h (star x*y)
      conj_inner_symm := by
        intro x y
        change star (h (star y*x)) = h (star x*y)
        rw [← hermitian, star_mul, star_star]
      re_inner_nonneg := positive
      add_left := by
        intro x y w
        change h (star (x+y)*w) = h (star x*w) + h (star y*w)
        rw [star_add, add_mul, map_add]
      smul_left := by
        intro x y c
        change h (star (c • x)*y) = star c * h (star x*y)
        rw [star_smul, smul_mul_assoc, map_smul, smul_eq_mul]
      definite := faithful }
  letI : NormedAddCommGroup H := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ H := InnerProductSpace.ofCore _
  have hform (a b : H) : inner ℂ a b = h (star a*b) := rfl
  have ht (x y : H ⊗[ℂ] H) : inner ℂ x y = tensorTrace h (star x*y) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul c d => simp only [TensorProduct.inner_tmul, hform, TensorProduct.star_tmul,
          tmul_mul_tmul, tensorTrace_tmul]
      | add u v hu hv => simp only [inner_add_right, mul_add, map_add, hu, hv]
    | add u v hu hv => simp only [inner_add_left, star_add, add_mul, map_add, hu, hv]
  exact inner_self_eq_zero.mp ((ht z z).trans hz)

theorem finite_kac_left_coideal [FiniteDimensional ℂ H] (K : Subalgebra ℂ H)
    (coideal : ∀ k ∈ K, comultiplication k ∈ Set.range (Algebra.TensorProduct.map (AlgHom.id ℂ H) K.val))
    (h : H →ₗ[ℂ] ℂ) (tr : ∀ x y : H, h (x*y) = h (y*x))
    (haarLeft : ∀ a : H, leftEval h (comultiplication a) = h a • (1 : H))
    (haarRight : ∀ a : H, rightEval h (comultiplication a) = h a • (1 : H))
    (hermitian : ∀ a : H, h (star a) = star (h a))
    (positive : ∀ a : H, 0 ≤ (h (star a * a)).re)
    (faithful : ∀ a : H, h (star a * a) = 0 → a = 0)
    (starComul : ∀ a : H, comultiplication (star a) = star (comultiplication a)) :
    ∀ k ∈ K, star k ∈ K :=
  left_coideal_star_closed K coideal h tr haarLeft haarRight hermitian faithful
    (tensorTrace_faithful h hermitian positive faithful) starComul
    (moments_detect_counit h fun _ hid he => idempotent_trace_detects h tr faithful hid he)

end Hopf

end KacCoideal

theorem OMA.solution : type_of% @OMA.S_mo_511454.main := by
  intro H _ _ _ _ hKac K hK
  obtain ⟨hfinite, hcomul, h, hHaar⟩ := hKac
  letI : Module.Finite ℂ H := hfinite
  exact KacCoideal.finite_kac_left_coideal K hK h hHaar.trace hHaar.leftInvariant
    hHaar.rightInvariant hHaar.hermitian hHaar.positive hHaar.faithful hcomul
