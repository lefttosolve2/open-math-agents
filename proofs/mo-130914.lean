import OMAStatements.S_mo_130914
import Mathlib

-- Problem: mo-130914
-- Upstream: https://mathoverflow.net/questions/130914
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux130914
open OMA.S_mo_130914 CliffordAlgebra

lemma comm1 {R : Type*} [Ring R] (xa yb xv c : R) (h1 : yb * xv + xv * yb = c)
    (h2 : xa * xv + xv * xa = 0) (hc : xa * c = c * xa) :
    xa * yb * xv - xv * (xa * yb) = c * xa := by
  have e1 := eq_sub_of_add_eq h1
  have e2 := eq_neg_of_add_eq_zero_left h2
  rw [mul_assoc, e1, mul_sub, ← mul_assoc xa xv, e2, hc]
  noncomm_ring

lemma comm2 {R : Type*} [Ring R] (xa yb yf c : R) (h1 : yb * yf + yf * yb = 0)
    (h2 : xa * yf + yf * xa = c) :
    xa * yb * yf - yf * (xa * yb) = -(c * yb) := by
  have e1 := eq_neg_of_add_eq_zero_left h1
  have e2 := eq_sub_of_add_eq h2
  rw [mul_assoc, e1, mul_neg, ← mul_assoc xa yf, e2]
  noncomm_ring

lemma splitForm_apply (n : ℕ) (a b : Fin n → ℂ) : splitForm n (a, b) = ∑ i, a i * b i := by
  simp [splitForm]

variable {n : ℕ}

noncomputable def X (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] CliffordAlgebra (splitForm n) :=
  (ι (splitForm n)).comp (LinearMap.inl ℂ _ _)
noncomputable def Y (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] CliffordAlgebra (splitForm n) :=
  (ι (splitForm n)).comp (LinearMap.inr ℂ _ _)

lemma XX (a b : Fin n → ℂ) : X n a * X n b + X n b * X n a = 0 := by
  simp only [X, LinearMap.comp_apply, LinearMap.inl_apply]
  rw [ι_mul_ι_add_swap]
  simp [QuadraticMap.polar, splitForm_apply]

lemma YY (a b : Fin n → ℂ) : Y n a * Y n b + Y n b * Y n a = 0 := by
  simp only [Y, LinearMap.comp_apply, LinearMap.inr_apply]
  rw [ι_mul_ι_add_swap]
  simp [QuadraticMap.polar, splitForm_apply]

lemma XY (a b : Fin n → ℂ) :
    X n a * Y n b + Y n b * X n a = algebraMap ℂ _ (∑ i, a i * b i) := by
  simp only [X, Y, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
  rw [ι_mul_ι_add_swap]
  simp [QuadraticMap.polar, splitForm_apply]

lemma YX (a b : Fin n → ℂ) :
    Y n b * X n a + X n a * Y n b = algebraMap ℂ _ (∑ i, a i * b i) := by
  rw [add_comm, XY]

noncomputable def e (j : Fin n) : Fin n → ℂ := Pi.single j 1

noncomputable def rho (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] CliffordAlgebra (splitForm n) where
  toFun A := ∑ j, X n (A.mulVec (e j)) * Y n (e j)
  map_add' A B := by simp [Matrix.add_mulVec, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by simp [Matrix.smul_mulVec, Finset.smul_sum]

lemma rho_apply (A : Matrix (Fin n) (Fin n) ℂ) :
    rho n A = ∑ j, X n (A.mulVec (e j)) * Y n (e j) := rfl

lemma mulVec_expand (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    A.mulVec v = ∑ j, v j • A.mulVec (e j) := by
  ext i
  simp [e, Matrix.mulVec, dotProduct, mul_comm]

lemma mulVec_e (A : Matrix (Fin n) (Fin n) ℂ) (j i : Fin n) : A.mulVec (e j) i = A i j := by
  simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]

lemma commX (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    rho n A * X n v - X n v * rho n A = X n (A.mulVec v) := by
  rw [rho_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [mulVec_expand A v, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [comm1 _ _ _ _ (YX v (e j)) (XX _ _) (Algebra.commutes _ _).symm]
  have : ∑ i, v i * e j i = v j := by simp [e, Pi.single_apply]
  rw [this, map_smul, Algebra.smul_def]

lemma commY (A : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → ℂ) :
    rho n A * Y n f - Y n f * rho n A = - Y n (A.transpose.mulVec f) := by
  rw [rho_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have : A.transpose.mulVec f = ∑ j, (∑ i, A i j * f i) • e j := by
    ext i
    simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [this, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [comm2 _ _ _ _ (YY _ _) (XY (A.mulVec (e j)) f)]
  simp only [mulVec_e]
  rw [LinearMap.map_smul, Algebra.smul_def]

lemma swap (A B : Matrix (Fin n) (Fin n) ℂ) :
    ∑ j, X n (B.mulVec (e j)) * Y n (A.transpose.mulVec (e j))
      = ∑ k, X n (B.mulVec (A.mulVec (e k))) * Y n (e k) := by
  have h1 : ∀ j, A.transpose.mulVec (e j) = ∑ k, A j k • e k := by
    intro j; ext i
    simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
  have h2 : ∀ k, B.mulVec (A.mulVec (e k)) = ∑ j, A j k • B.mulVec (e j) := by
    intro k
    rw [mulVec_expand B]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_e]
  simp only [h1, h2, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc]
  exact Finset.sum_comm

end OMA.Aux130914

open OMA.Aux130914 in
theorem OMA.solution : type_of% @OMA.S_mo_130914.main := by
  intro n
  refine ⟨rho n, ?_, ?_⟩
  · intro A B
    have key : rho n A * rho n B - rho n B * rho n A
        = rho n (A * B) - rho n (B * A) := by
      rw [rho_apply (A * B), rho_apply (B * A)]
      simp only [← Matrix.mulVec_mulVec]
      rw [← swap A B, rho_apply B, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hx := commX A (B.mulVec (e j))
      have hy := commY A (e j)
      rw [← hx, ← sub_eq_zero]
      have : Y n (A.transpose.mulVec (e j)) = -(rho n A * Y n (e j) - Y n (e j) * rho n A) := by
        rw [hy, neg_neg]
      rw [this]
      noncomm_ring
    rw [map_sub, key]
  · intro A v f
    have : CliffordAlgebra.ι (OMA.S_mo_130914.splitForm n) (v, f) = X n v + Y n f := by
      simp [X, Y, ← map_add]
    rw [this]
    have : CliffordAlgebra.ι (OMA.S_mo_130914.splitForm n) (A.mulVec v, -(A.transpose.mulVec f))
        = X n (A.mulVec v) - Y n (A.transpose.mulVec f) := by
      simp [X, Y, ← map_sub]
    rw [this, ← commX, ← neg_eq_iff_eq_neg.mpr (commY A f)]
    noncomm_ring
