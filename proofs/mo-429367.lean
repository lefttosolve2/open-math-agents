import OMAStatements.S_mo_429367
import Mathlib

open OMA.S_mo_429367 Polynomial

private noncomputable def detDeriv {n : ℕ} (M B : Mat n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M (σ j) j) * B (σ i) i

private theorem hasDeriv_det {n : ℕ} (A : ℝ → Mat n) (B : Mat n) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (B i j) t) :
    HasDerivAt (fun s => (A s).det) (detDeriv (A t) B) t := by
  unfold detDeriv
  simp only [Matrix.det_apply']
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  simpa only [smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hA (σ i) i))

theorem OMA.solution : type_of% @OMA.S_mo_429367.main := by
  intro n A B t hA
  let M : Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
    fun i j => C (A t i j) + C (B i j) * X
  let P := M.det
  have he (u : ℝ) : P.eval u = (A t + u • B).det := by
    change (Polynomial.evalRingHom u) M.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    change (C (A t i j) + C (B i j) * X).eval u =
      A t i j + u * B i j
    rw [eval_add, eval_mul, eval_C, eval_C, eval_X, mul_comm (B i j)]
  refine ⟨P, he, ?_, ?_, ?_⟩
  · simpa [coeff_zero_eq_eval_zero] using he 0
  · have hcurve (i j : Fin n) :
        HasDerivAt (fun u : ℝ => (A t + u • B) i j) (B i j) 0 := by
      simpa [add_comm, mul_comm] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (B i j)).const_add (A t i j)
    have ht := hasDeriv_det (fun u : ℝ => A t + u • B) B 0 hcurve
    have hv : (fun u : ℝ => (A t + u • B).det) = fun u => P.eval u :=
      funext fun u => (he u).symm
    rw [hv] at ht
    have hcoeff : P.derivative.eval 0 = P.coeff 1 := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative]
      simp
    rw [← hcoeff, ← (P.hasDerivAt 0).deriv, ht.deriv,
      (hasDeriv_det A B t hA).deriv, zero_smul, add_zero]
  · change M.det.coeff n = B.det
    simp only [Matrix.det_apply', finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro σ _
    have hsign : (((Equiv.Perm.sign σ : ℤ) : Polynomial ℝ)) =
        C ((Equiv.Perm.sign σ : ℤ) : ℝ) := by simp
    rw [hsign, coeff_C_mul]
    congr 1
    have hdeg (i : Fin n) (_ : i ∈ Finset.univ) : (M (σ i) i).natDegree ≤ 1 := by
      exact (natDegree_add_le _ _).trans (max_le (by simp)
        ((natDegree_mul_le).trans (by simp)))
    simpa [M, coeff_add, coeff_C_mul_X] using
      (coeff_prod_of_natDegree_le (s := Finset.univ) (fun i => M (σ i) i) 1 hdeg)
