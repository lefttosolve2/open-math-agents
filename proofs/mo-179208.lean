import OMAStatements.S_mo_179208
import Mathlib

namespace H179208
open MvPolynomial

variable {k : Type*} [Field k]

lemma chain {σ τ : Type*} [Fintype σ] (ψ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (q : MvPolynomial σ k) (l : τ) :
    pderiv l (ψ q) = ∑ i, ψ (pderiv i q) * pderiv l (ψ (X i)) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [show ψ (C a) = C a from ψ.commutes a]
    simp
  | add p q hp hq =>
    simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, pderiv_mul, hp]
    simp only [pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, pderiv_X,
      Pi.single_apply]
    rw [Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl; intro i _; ring
    · simp

lemma eval_alg {σ τ : Type*} (ψ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) (z : τ → k)
    (h : MvPolynomial σ k) : eval z (ψ h) = eval (fun i => eval z (ψ (X i))) h := by
  have : (aeval z).comp ψ = aeval (fun i => eval z (ψ (X i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  have := congrArg (fun f => f h) this
  simpa [MvPolynomial.coe_aeval_eq_eval] using this

lemma chainE {σ τ : Type*} [Fintype σ] (ψ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k)
    (q : MvPolynomial σ k) (l : τ) :
    pderiv l (ψ q) = ∑ i, ψ (pderiv i q) * pderiv l (ψ (X i)) := chain ψ.toAlgHom q l

lemma evalE {σ τ : Type*} (ψ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k) (z : τ → k)
    (h : MvPolynomial σ k) : eval z (ψ h) = eval (fun i => eval z (ψ (X i))) h :=
  eval_alg ψ.toAlgHom z h

lemma phiC {σ τ : Type*} (ψ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k) (a : k) :
    ψ (C a) = C a := ψ.commutes a

lemma linAct_X {n : ℕ} (A : Matrix (Fin n) (Fin n) k) (j : Fin n) :
    OMA.S_mo_179208.linAct A (X j) = ∑ m, C (A j m) * X m := by
  simp [OMA.S_mo_179208.linAct]

lemma eval_linAct {n : ℕ} (A : Matrix (Fin n) (Fin n) k) (h : MvPolynomial (Fin n) k) :
    eval 0 (OMA.S_mo_179208.linAct A h) = eval 0 h := by
  rw [eval_alg]
  have : (fun j => eval 0 (OMA.S_mo_179208.linAct A (X j))) = 0 := by
    funext j
    rw [linAct_X]
    simp
  rw [this]

lemma pderiv_linAct_X {n : ℕ} (A : Matrix (Fin n) (Fin n) k) (j l : Fin n) :
    pderiv l (OMA.S_mo_179208.linAct A (X j)) = C (A j l) := by
  classical
  rw [linAct_X, map_sum]
  simp only [pderiv_C_mul, pderiv_X, Pi.single_apply]
  simp

end H179208

open MvPolynomial H179208 in
theorem OMA.solution : type_of% @OMA.S_mo_179208.main := by
  intro k _ G _ n m ρ ρ' φ hφ
  classical
  set c : Fin m → k := fun i => eval 0 (φ (X i)) with hc
  have hG0 : ∀ j, eval c (φ.symm (X j)) = 0 := by
    intro j
    have := evalE φ 0 (φ.symm (X j))
    rw [AlgEquiv.apply_symm_apply, eval_X] at this
    rw [hc]; exact this.symm
  have hsymm : ∀ h, eval c (φ.symm h) = eval 0 h := by
    intro h
    rw [evalE]
    have : (fun j => eval c (φ.symm (X j))) = 0 := funext hG0
    rw [this]
  have hfwd : ∀ h, eval 0 (φ h) = eval c h := by
    intro h; rw [evalE]
  refine ⟨Matrix.of fun i l => eval 0 (pderiv l (φ (X i))),
    Matrix.of fun j i => eval c (pderiv i (φ.symm (X j))), ?_, ?_, ?_⟩
  · -- P * Q = 1
    refine Matrix.ext fun i l => ?_
    have h1 := chainE φ.symm (φ (X i)) l
    rw [AlgEquiv.symm_apply_apply] at h1
    have h2 := congrArg (eval c) h1
    simp only [map_sum, map_mul, hsymm] at h2
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [pderiv_X] at h2
    rw [← h2, Pi.single_apply]
    split_ifs <;> simp
  · -- Q * P = 1
    refine Matrix.ext fun j l => ?_
    have h1 := chainE φ (φ.symm (X j)) l
    rw [AlgEquiv.apply_symm_apply] at h1
    have h2 := congrArg (eval 0) h1
    simp only [map_sum, map_mul, hfwd] at h2
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [pderiv_X] at h2
    rw [← h2, Pi.single_apply]
    split_ifs <;> simp
  · intro g
    refine Matrix.ext fun i l => ?_
    have h0 : eval 0 (pderiv l (OMA.S_mo_179208.linAct (ρ g) (φ (X i)))) =
        eval 0 (pderiv l (φ (OMA.S_mo_179208.linAct (ρ' g) (X i)))) := by rw [hφ]
    rw [chain, linAct_X, map_sum] at h0
    simp only [map_sum, map_mul, eval_linAct, pderiv_linAct_X, phiC, pderiv_C_mul, eval_C] at h0
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [h0]
