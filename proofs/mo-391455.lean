import OMAStatements.S_mo_391455

namespace OMA.S_mo_391455

open TensorProduct Coalgebra HopfAlgebra WithConv
open scoped TensorProduct

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

private noncomputable def contract : (A ⊗[k] A) →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ (antipode k).rTensor A

private noncomputable def reverseContract : (A ⊗[k] A) →ₗ[k] A :=
  contract ∘ₗ (TensorProduct.comm k A A).toLinearMap

@[simp] private lemma contract_tmul (a b : A) :
    contract (a ⊗ₜ[k] b) = (antipode k) a * b := rfl

@[simp] private lemma reverseContract_tmul (a b : A) :
    reverseContract (a ⊗ₜ[k] b) = (antipode k) b * a := rfl

private lemma drinfeld_eq (r : A ⊗[k] A) : drinfeld r = reverseContract r := rfl

@[simp] private lemma contract_delta (x : A) :
    contract ((comul (R := k)) x) = algebraMap k A ((counit (R := k)) x) :=
  HopfAlgebra.mul_antipode_rTensor_comul_apply x

@[simp] private lemma reverseContract_one : reverseContract (1 : A ⊗[k] A) = 1 := by
  simp [Algebra.TensorProduct.one_def]

@[simp] private lemma leg12_tmul (a b : A) :
    leg12 (a ⊗ₜ[k] b) = (a ⊗ₜ[k] b) ⊗ₜ[k] (1 : A) := rfl

@[simp] private lemma leg13_tmul (a b : A) :
    leg13 (a ⊗ₜ[k] b) = (a ⊗ₜ[k] (1 : A)) ⊗ₜ[k] b := rfl

@[simp] private lemma leg23_tmul (a b : A) :
    leg23 (a ⊗ₜ[k] b) = ((1 : A) ⊗ₜ[k] a) ⊗ₜ[k] b := rfl

private noncomputable def counitFirst : (A ⊗[k] A) →ₐ[k] A :=
  (Algebra.TensorProduct.lid k A).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A) (AlgHom.id k A))

private noncomputable def counitSecond : (A ⊗[k] A) →ₐ[k] A :=
  (Algebra.TensorProduct.rid k k A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.counitAlgHom k A))

@[simp] private lemma counitFirst_tmul (a b : A) :
    counitFirst (a ⊗ₜ[k] b) = (counit (R := k)) a • b := rfl

@[simp] private lemma counitSecond_tmul (a b : A) :
    counitSecond (a ⊗ₜ[k] b) = (counit (R := k)) b • a := rfl

@[simp] private lemma counitFirst_delta (x : A) : counitFirst ((comul (R := k)) x) = x := by
  have h (t : A ⊗[k] A) : counitFirst t = TensorProduct.lid k A ((counit (R := k)).rTensor A t) := by
    refine t.induction_on (by simp) (fun a b => rfl) ?_
    intro a b ha hb
    simp [ha, hb]
  rw [h, Coalgebra.rTensor_counit_comul]
  simp

@[simp] private lemma counitSecond_delta (x : A) : counitSecond ((comul (R := k)) x) = x := by
  have h (t : A ⊗[k] A) : counitSecond t = TensorProduct.rid k A ((counit (R := k)).lTensor A t) := by
    refine t.induction_on (by simp) (fun a b => rfl) ?_
    intro a b ha hb
    simp [ha, hb]
  rw [h, Coalgebra.lTensor_counit_comul]
  simp

private lemma normalized_first (q : Quasitriangular k A) :
    counitFirst (q.R : A ⊗[k] A) = 1 := by
  let f : ((A ⊗[k] A) ⊗[k] A) →ₐ[k] (A ⊗[k] A) :=
    Algebra.TensorProduct.map (counitFirst (k := k) (A := A)) (AlgHom.id k A)
  have hf (x : A ⊗[k] A) (b : A) : f (x ⊗ₜ[k] b) = counitFirst x ⊗ₜ[k] b := rfl
  have h₁ (r : A ⊗[k] A) : f ((comul (R := k)).rTensor A r) = r := by
    refine r.induction_on (by simp) (fun a b => by simp [hf]) ?_
    intro x y hx hy
    simp [hx, hy]
  have h₂ (r : A ⊗[k] A) : f (leg13 r) = (1 : A) ⊗ₜ[k] counitFirst r := by
    refine r.induction_on (by simp) (fun a b => by simp [hf, TensorProduct.smul_tmul']) ?_
    intro x y hx hy
    simp [hx, hy, tmul_add]
  have h₃ (r : A ⊗[k] A) : f (leg23 r) = r := by
    refine r.induction_on (by simp) (fun a b => by simp [hf]) ?_
    intro x y hx hy
    simp [hx, hy]
  have h := congrArg f q.comul_left
  rw [map_mul, h₁, h₂, h₃] at h
  have ht : (1 : A) ⊗ₜ[k] counitFirst (q.R : A ⊗[k] A) = 1 :=
    (Units.mul_left_inj q.R).mp (by simpa only [one_mul] using h.symm)
  have h' := congrArg (counitFirst (k := k) (A := A)) ht
  simpa using h'

private lemma normalized_second (q : Quasitriangular k A) :
    counitSecond (q.R : A ⊗[k] A) = 1 := by
  let f : ((A ⊗[k] A) ⊗[k] A) →ₐ[k] (A ⊗[k] A) :=
    (Algebra.TensorProduct.rid k k (A ⊗[k] A)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k (A ⊗[k] A)) (Bialgebra.counitAlgHom k A))
  have hf (x : A ⊗[k] A) (b : A) : f (x ⊗ₜ[k] b) = (counit (R := k)) b • x := rfl
  have haux (a : A) (r : A ⊗[k] A) : f ((TensorProduct.assoc k A A A).symm (a ⊗ₜ[k] r)) =
      a ⊗ₜ[k] counitSecond r := by
    refine r.induction_on (by simp) (fun b c => by simp [hf, tmul_smul]) ?_
    intro x y hx hy
    simp [hx, hy, tmul_add]
  have h₁ (r : A ⊗[k] A) :
      f ((TensorProduct.assoc k A A A).symm ((comul (R := k)).lTensor A r)) = r := by
    refine r.induction_on (by simp) (fun a b => by simp [haux]) ?_
    intro x y hx hy
    simp [hx, hy]
  have h₂ (r : A ⊗[k] A) : f (leg13 r) = counitSecond r ⊗ₜ[k] (1 : A) := by
    refine r.induction_on (by simp) (fun a b => by simp [hf, TensorProduct.smul_tmul']) ?_
    intro x y hx hy
    simp [hx, hy, add_tmul]
  have h₃ (r : A ⊗[k] A) : f (leg12 r) = r := by
    refine r.induction_on (by simp) (fun a b => by simp [hf]) ?_
    intro x y hx hy
    simp [hx, hy]
  have h := congrArg f q.comul_right
  rw [map_mul, h₁, h₂, h₃] at h
  have ht : counitSecond (q.R : A ⊗[k] A) ⊗ₜ[k] (1 : A) = 1 :=
    (Units.mul_left_inj q.R).mp (by simpa only [one_mul] using h.symm)
  have h' := congrArg (counitSecond (k := k) (A := A)) ht
  simpa using h'

/-- The inverse of the R-matrix is obtained by applying the antipode to its first leg. -/
private lemma antipode_first_R (q : Quasitriangular k A) :
    (antipode k).rTensor A (q.R : A ⊗[k] A) = (↑(q.R⁻¹) : A ⊗[k] A) := by
  let f : ((A ⊗[k] A) ⊗[k] A) →ₗ[k] (A ⊗[k] A) := contract.rTensor A
  have hf (t : A ⊗[k] A) (a : A) : f (t ⊗ₜ[k] a) = contract t ⊗ₜ[k] a := rfl
  have hleft (r : A ⊗[k] A) : f ((comul (R := k)).rTensor A r) = (1 : A) ⊗ₜ[k] counitFirst r := by
    refine r.induction_on (by simp) (fun a b => by
      simp [hf, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul', tmul_smul]) ?_
    intro x y hx hy
    simp [hx, hy, tmul_add]
  have hright (r t : A ⊗[k] A) : f (leg13 r * leg23 t) = (antipode k).rTensor A r * t := by
    refine r.induction_on (by simp) (fun a b => ?_) ?_
    · refine t.induction_on (by simp) (fun c d => by
        simp [hf, Algebra.TensorProduct.tmul_mul_tmul]) ?_
      intro x y hx hy
      simp only [map_add, mul_add, hx, hy]
    · intro x y hx hy
      simp [add_mul, hx, hy]
  have h := congrArg f q.comul_left
  rw [hleft, hright, normalized_first, ← Algebra.TensorProduct.one_def] at h
  exact Units.eq_inv_of_mul_eq_one_right h.symm

/-- Applying the antipode on both legs preserves the universal R-matrix. -/
private lemma antipodes_R (q : Quasitriangular k A) :
    TensorProduct.map (antipode k) (antipode k) (q.R : A ⊗[k] A) = (q.R : A ⊗[k] A) := by
  let f : ((A ⊗[k] A) ⊗[k] A) →ₗ[k] (A ⊗[k] A) :=
    TensorProduct.map (antipode k) contract ∘ₗ (TensorProduct.assoc k A A A).toLinearMap
  have hf (a : A) (t : A ⊗[k] A) :
      f ((TensorProduct.assoc k A A A).symm (a ⊗ₜ[k] t)) = (antipode k) a ⊗ₜ[k] contract t := by
    exact congrArg (TensorProduct.map (antipode k) contract)
      ((TensorProduct.assoc k A A A).apply_symm_apply (a ⊗ₜ[k] t))
  have hleft (r : A ⊗[k] A) :
      f ((TensorProduct.assoc k A A A).symm ((comul (R := k)).lTensor A r)) =
        (antipode k) (counitSecond r) ⊗ₜ[k] (1 : A) := by
    refine r.induction_on (by simp) (fun a b => by
      simp [hf, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul', tmul_smul]) ?_
    intro x y hx hy
    simp [hx, hy, add_tmul]
  have hright (r t : A ⊗[k] A) :
      f (leg13 r * leg12 t) = TensorProduct.map (antipode k) (antipode k) t * (antipode k).rTensor A r := by
    refine r.induction_on (by simp) (fun a b => ?_) ?_
    · refine t.induction_on (by simp) (fun c d => ?_) ?_
      · simp only [leg13_tmul, leg12_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [show ((a * c) ⊗ₜ[k] d) ⊗ₜ[k] b =
          (TensorProduct.assoc k A A A).symm ((a * c) ⊗ₜ[k] (d ⊗ₜ[k] b)) from rfl]
        rw [hf]
        simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib]
      · intro x y hx hy
        simp only [map_add, mul_add, hx, hy, add_mul]
    · intro x y hx hy
      simp [add_mul, hx, hy, mul_add]
  have h := congrArg f q.comul_right
  rw [hleft, hright, normalized_second, antipode_one, ← Algebra.TensorProduct.one_def,
    antipode_first_R] at h
  exact Units.mul_inv_eq_one.mp h.symm

private lemma contract_mul_tmul (t : A ⊗[k] A) (a b : A) :
    contract (t * (a ⊗ₜ[k] b)) = (antipode k) a * contract t * b := by
  refine t.induction_on (by simp) (fun c d => ?_) ?_
  · simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
  · intro x y hx hy
    simp [add_mul, mul_add, hx, hy]

private lemma reverse_mul_tmul (t : A ⊗[k] A) (a b : A) :
    reverseContract (t * (a ⊗ₜ[k] b)) = (antipode k) b * reverseContract t * a := by
  refine t.induction_on (by simp) (fun c d => ?_) ?_
  · simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
  · intro x y hx hy
    simp [add_mul, mul_add, hx, hy]

private lemma reverse_flip_mul (t r : A ⊗[k] A) :
    reverseContract ((Algebra.TensorProduct.comm k A A) t * r) =
      reverseContract ((contract t ⊗ₜ[k] (1 : A)) * r) := by
  refine t.induction_on (by simp) (fun a b => ?_) ?_
  · refine r.induction_on (by simp) (fun c d => ?_) ?_
    · simp [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        antipode_mul_antidistrib, mul_assoc]
    · intro x y hx hy
      simp only [map_add, mul_add, hx, hy]
  · intro x y hx hy
    simp [add_tmul, add_mul, hx, hy]

private lemma reverse_algebraMap (c : k) (t : A ⊗[k] A) :
    reverseContract (((algebraMap k A c) ⊗ₜ[k] (1 : A)) * t) = c • reverseContract t := by
  rw [← Algebra.TensorProduct.algebraMap_apply, ← Algebra.smul_def, map_smul]

/-- The Drinfeld element intertwines the identity and the square of the antipode. -/
private lemma drinfeld_intertwines (q : Quasitriangular k A) (a : A) :
    drinfeld (q.R : A ⊗[k] A) * a = (antipode k) ((antipode k) a) * drinfeld (q.R : A ⊗[k] A) := by
  let u := drinfeld (q.R : A ⊗[k] A)
  -- Convolution into the opposite algebra reverses the multiplication of the terms.
  let opMap : A →ₗ[k] Aᵐᵒᵖ := (MulOpposite.opLinearEquiv k).toLinearMap
  let f := toConv (opMap.comp (LinearMap.mulLeft k u))
  let g := toConv (opMap.comp (LinearMap.mulRight k u ∘ₗ (antipode k).comp (antipode k)))
  let s := toConv (opMap.comp (antipode k))
  let s2 := toConv (opMap.comp ((antipode k).comp (antipode k)))
  have intertwine_sum (x : A) (d : Coalgebra.Repr k x (A × A)) :
      ∑ i ∈ d.index, (antipode k) (d.right i) * (u * d.left i) = (counit (R := k)) x • u := by
    have h := congrArg reverseContract (q.intertwine x)
    rw [reverse_flip_mul, contract_delta, reverse_algebraMap] at h
    rw [← d.eq, Finset.mul_sum, map_sum] at h
    simp_rw [reverse_mul_tmul] at h
    simpa only [← drinfeld_eq, mul_assoc, u] using h
  have hf : f * s = g * s := by
    ext x
    let d := Coalgebra.Repr.arbitrary k x
    rw [d.convMul_apply, d.convMul_apply]
    have hd := congrArg (antipode k) (sum_antipode_mul_eq_smul d)
    simp only [map_sum, antipode_mul_antidistrib, map_smul, antipode_one] at hd
    have hg := congrArg (fun y : A => y * u) hd
    rw [Finset.sum_mul, smul_mul_assoc, one_mul] at hg
    have he := (intertwine_sum x d).trans hg.symm
    apply MulOpposite.unop_injective
    simpa only [f, g, s, ofConv_toConv, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, opMap, MulOpposite.coe_opLinearEquiv_toLinearMap,
      Finset.unop_sum, MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc] using he
  -- The ordinary antipode law, followed by the antipode, gives the right inverse.
  have hs : s * s2 = 1 := by
    ext x
    let d := Coalgebra.Repr.arbitrary k x
    rw [d.convMul_apply, LinearMap.convOne_apply]
    have hd := congrArg (antipode k) (sum_mul_antipode_eq_smul d)
    apply MulOpposite.unop_injective
    simpa [s, s2, opMap, antipode_mul_antidistrib, Algebra.algebraMap_eq_smul_one] using hd
  have he : f = g := by
    simpa only [mul_assoc, hs, mul_one] using congrArg (fun z => z * s2) hf
  exact MulOpposite.op_injective (congrArg (fun z : WithConv (A →ₗ[k] Aᵐᵒᵖ) => z a) he)

private lemma drinfeld_antipode_commute (q : Quasitriangular k A) :
    Commute (drinfeld (q.R : A ⊗[k] A)) ((antipode k) (drinfeld (q.R : A ⊗[k] A))) := by
  have hs (r : A ⊗[k] A) :
      (antipode k) ((antipode k) (reverseContract r)) =
        reverseContract (TensorProduct.map (antipode k) (antipode k) (TensorProduct.map (antipode k) (antipode k) r)) := by
    refine r.induction_on (by simp) (fun a b => ?_) ?_
    · simp [antipode_mul_antidistrib]
    · intro x y hx hy
      simp [hx, hy]
  have hu := hs (q.R : A ⊗[k] A)
  rw [antipodes_R, antipodes_R, ← drinfeld_eq] at hu
  have h := drinfeld_intertwines q ((antipode k) (drinfeld (q.R : A ⊗[k] A)))
  rw [congrArg (antipode k) hu] at h
  exact h

private lemma drinfeld_left_inverse (q : Quasitriangular k A) :
    ∃ t : A, t * drinfeld (q.R : A ⊗[k] A) = 1 := by
  obtain ⟨n, a, b, hab⟩ := TensorProduct.exists_sum_tmul_eq (↑(q.R⁻¹) : A ⊗[k] A)
  refine ⟨∑ i, (antipode k) (b i) * (antipode k) ((antipode k) (a i)), ?_⟩
  have h := congrArg (reverseContract (k := k)) (Units.mul_inv q.R)
  rw [reverseContract_one, hab, Finset.mul_sum, map_sum] at h
  simp_rw [reverse_mul_tmul, ← drinfeld_eq, mul_assoc, drinfeld_intertwines q] at h
  simpa only [Finset.sum_mul, mul_assoc] using h

private lemma contract_monodromy (q : Quasitriangular k A) :
    contract (↑(monodromy q.R) : A ⊗[k] A) = drinfeld (q.R : A ⊗[k] A) * (antipode k) (drinfeld (q.R : A ⊗[k] A)) := by
  have h (t : A ⊗[k] A) : contract ((Algebra.TensorProduct.comm k A A) (q.R : A ⊗[k] A) * t) =
      (antipode k) (reverseContract t) * drinfeld (q.R : A ⊗[k] A) := by
    refine t.induction_on (by simp) (fun a b => ?_) ?_
    · rw [contract_mul_tmul]
      change (antipode k) a * drinfeld (q.R : A ⊗[k] A) * b = _
      rw [mul_assoc, drinfeld_intertwines q b]
      simp [antipode_mul_antidistrib, mul_assoc]
    · intro x y hx hy
      simp [mul_add, add_mul, hx, hy]
  change contract ((Algebra.TensorProduct.comm k A A) (q.R : A ⊗[k] A) * (q.R : A ⊗[k] A)) = _
  rw [h, ← drinfeld_eq, (drinfeld_antipode_commute q).eq]

private lemma contract_delta_mul (a : A) (t : A ⊗[k] A) :
    contract ((comul (R := k)) a * t) = (counit (R := k)) a • contract t := by
  refine t.induction_on (by simp) (fun b c => ?_) ?_
  · rw [contract_mul_tmul, contract_delta, Algebra.algebraMap_eq_smul_one,
      mul_smul_comm, mul_one, smul_mul_assoc, contract_tmul]
  · intro x y hx hy
    simp [mul_add, smul_add, hx, hy]

private lemma central_tmul (v : A) (hv : ∀ a : A, Commute v a) (t : A ⊗[k] A) :
    (v ⊗ₜ[k] v) * t = t * (v ⊗ₜ[k] v) := by
  refine t.induction_on (by simp) (fun a b => ?_) ?_
  · simp only [Algebra.TensorProduct.tmul_mul_tmul, (hv a).eq, (hv b).eq]
  · intro x y hx hy
    rw [mul_add, add_mul, hx, hy]

/-- Apply the antipode contraction to the coproduct relation multiplied by the monodromy. -/
private lemma ribbon_antipode_product (q : Quasitriangular k A) (v : A)
    (hv : ∀ a : A, Commute v a) (h2 : coproductAxiom q.R v) :
    (antipode k) v * v = (counit (R := k)) v •
      (drinfeld (q.R : A ⊗[k] A) * (antipode k) (drinfeld (q.R : A ⊗[k] A))) := by
  have hQ : (comul (R := k)) v * (↑(monodromy q.R) : A ⊗[k] A) = v ⊗ₜ[k] v := by
    rw [coproductAxiom] at h2
    rw [h2, mul_assoc, central_tmul v hv, ← mul_assoc, Units.inv_mul, one_mul]
  calc
    (antipode k) v * v = contract (v ⊗ₜ[k] v) := (contract_tmul v v).symm
    _ = contract ((comul (R := k)) v * (↑(monodromy q.R) : A ⊗[k] A)) := congrArg contract hQ.symm
    _ = _ := by rw [contract_delta_mul, contract_monodromy]

private lemma ribbon_right_inverse (q : Quasitriangular k A) (v : A)
    (hv : ∀ a : A, Commute v a)
    (h1 : v ^ 2 = drinfeld (q.R : A ⊗[k] A) * (antipode k) (drinfeld (q.R : A ⊗[k] A))) :
    ∃ w : A, v * w = 1 := by
  let u := drinfeld (q.R : A ⊗[k] A)
  obtain ⟨t, ht⟩ := drinfeld_left_inverse q
  change t * u = 1 at ht
  have hs : (antipode k) u * (antipode k) t = 1 := by
    simpa only [antipode_mul_antidistrib, antipode_one] using congrArg (antipode k) ht
  use v * (t * (antipode k) t)
  calc
    v * (v * (t * (antipode k) t)) = v ^ 2 * t * (antipode k) t := by simp only [pow_two, mul_assoc]
    _ = t * (u * (antipode k) u) * (antipode k) t := by rw [((hv t).pow_left 2).eq, h1]
    _ = (t * u) * ((antipode k) u * (antipode k) t) := by simp only [mul_assoc]
    _ = 1 := by rw [ht, hs, one_mul]

end OMA.S_mo_391455

open OMA.S_mo_391455 in
theorem OMA.solution : type_of% @OMA.S_mo_391455.main := by
  intro k A _ _ _ q v hv
  dsimp only
  constructor
  · intro h1 h2
    obtain ⟨w, hw⟩ := ribbon_right_inverse q v hv h1
    have h := ribbon_antipode_product q v hv h2
    rw [← h1, pow_two, ← smul_mul_assoc] at h
    have hs := congrArg (fun x : A => x * w) h
    simp only [mul_assoc, hw, mul_one] at hs
    have hεw := congrArg (Coalgebra.counit (R := k)) hw
    rw [Bialgebra.counit_mul, Bialgebra.counit_one] at hεw
    have hne : Coalgebra.counit (R := k) v ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hεw
      exact zero_ne_one hεw
    have hε := congrArg (Coalgebra.counit (R := k)) hs
    have he : Coalgebra.counit (R := k) v = 1 := by
      rw [HopfAlgebra.counit_antipode, map_smul, smul_eq_mul] at hε
      exact (mul_left_cancel₀ hne (by simpa only [mul_one] using hε)).symm
    simpa only [he, one_smul] using hs
  · intro h2 h3 h4
    have h := ribbon_antipode_product q v hv h2
    simpa only [h3, h4, one_smul, pow_two] using h
