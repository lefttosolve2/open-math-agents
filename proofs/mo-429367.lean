import OMAStatements.S_mo_429367

namespace D8DeterminantTangent
open Polynomial OMA.S_mo_429367

noncomputable def polyMat {n : ℕ} (A B : Mat n) : Matrix (Fin n) (Fin n) ℝ[X] :=
  fun i j => C (A i j)+C (B i j)*X
noncomputable def tangent {n : ℕ} (A B : Mat n) : ℝ[X] := (polyMat A B).det

lemma eval_tangent {n : ℕ} (A B : Mat n) (u : ℝ) :
    (tangent A B).eval u=(A+u • B).det := by
  change (Polynomial.evalRingHom u) (polyMat A B).det=_
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [polyMat]
  ring

lemma entry_degree (a b : ℝ) : (C a+C b*X).natDegree ≤ 1 := by
  compute_degree

lemma top_coeff {n : ℕ} (A B : Mat n) : (tangent A B).coeff n=B.det := by
  classical
  have hp (σ : Equiv.Perm (Fin n)) :
      (∏ i : Fin n,polyMat A B (σ i) i).coeff n=∏ i : Fin n,B (σ i) i := by
    have h := Polynomial.coeff_prod_of_natDegree_le (s := Finset.univ)
      (fun i : Fin n => polyMat A B (σ i) i) 1
      (fun i _ => entry_degree (A (σ i) i) (B (σ i) i))
    simpa [polyMat] using h
  simp only [tangent,Matrix.det_apply,Polynomial.finsetSum_coeff,Polynomial.coeff_smul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [hp]

abbrev Raw (n : ℕ) := Fin n → Fin n → ℝ

def raw {n : ℕ} (M : Mat n) : Raw n := fun i j => M i j

def detFn (n : ℕ) (M : Raw n) : ℝ := (Matrix.of M).det

lemma det_differentiable (n : ℕ) : Differentiable ℝ (detFn n) := by
  classical
  have he : detFn n=(fun M : Raw n => ∑ σ : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)*∏ i : Fin n,M (σ i) i) := by
    funext M
    exact Matrix.det_apply' (Matrix.of M)
  rw [he]
  have hp (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
      Differentiable ℝ (fun M : Raw n => ∏ i ∈ S,M (σ i) i) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (differentiable_const (1:ℝ) : Differentiable ℝ (fun _ : Raw n => (1:ℝ)))
    | @insert i S hi ih =>
      have hrow : Differentiable ℝ (fun M : Raw n => M (σ i)) := differentiable_apply (σ i)
      have hcol : Differentiable ℝ (fun r : Fin n → ℝ => r i) := differentiable_apply i
      have hcoord : Differentiable ℝ (fun M : Raw n => M (σ i) i) := by
        simpa only [Function.comp_def] using hcol.comp hrow
      have heprod : (fun M : Raw n => ∏ j ∈ insert i S,M (σ j) j)=
          fun M => M (σ i) i*∏ j ∈ S,M (σ j) j := by
        funext M
        exact Finset.prod_insert hi
      rw [heprod]
      exact hcoord.fun_mul ih
  exact Differentiable.fun_sum (fun σ _ =>
    (hp σ Finset.univ).const_mul (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ))

lemma whole : ∀ (n : ℕ) (A : ℝ → Mat n) (B : Mat n) (t : ℝ),
    (∀ i j,HasDerivAt (fun s => A s i j) (B i j) t) →
    ∃ P : ℝ[X],(∀ u : ℝ,P.eval u=(A t+u • B).det) ∧
      P.coeff 0=(A t).det ∧ P.coeff 1=deriv (fun s => (A s).det) t ∧ P.coeff n=B.det := by
  intro n A B t h
  let P := tangent (A t) B
  have hA : HasDerivAt (fun s => raw (A s)) (raw B) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)
  have hline : HasDerivAt (fun u : ℝ => fun i j => A t i j+u*B i j) (raw B) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    simpa +unfoldPartialApp only [raw,zero_add,one_mul,id_eq] using
      ((hasDerivAt_id (0:ℝ)).mul_const (B i j)).const_add (A t i j)
  have hd := (det_differentiable n (raw (A t))).hasFDerivAt
  have hdA := hd.comp_hasDerivAt t hA
  have hdline := hd.comp_hasDerivAt_of_eq 0 hline (by ext i j;simp [raw])
  have hp := P.hasDerivAt (0:ℝ)
  have heval : P.eval=(fun u : ℝ => (A t+u • B).det) := funext (eval_tangent (A t) B)
  rw [heval] at hp
  have hc : P.coeff 1=deriv (fun s => (A s).det) t := by
    have he := hp.unique hdline
    have he' : P.coeff 1=(fderiv ℝ (detFn n) (raw (A t))) (raw B) := by
      simpa only [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative,
        zero_add,Nat.cast_zero,Nat.cast_one,mul_one] using he
    exact he'.trans hdA.deriv.symm
  refine ⟨P,eval_tangent (A t) B,?_,hc,top_coeff (A t) B⟩
  change (tangent (A t) B).coeff 0=(A t).det
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simpa only [zero_smul,add_zero] using eval_tangent (A t) B 0

end D8DeterminantTangent

theorem OMA.solution : type_of% @OMA.S_mo_429367.main := D8DeterminantTangent.whole
