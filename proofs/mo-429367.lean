import OMAStatements.S_mo_429367

namespace OMA.X_mo_429367

open Polynomial
open OMA.S_mo_429367

def detTangent {n : ℕ} (A B : Mat n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∑ i : Fin n, (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, A (σ j) j) • B (σ i) i

lemma determinant_hasDerivAt {n : ℕ} (A : ℝ → Mat n) (B : Mat n) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => A s i j) (B i j) t) :
    HasDerivAt (fun s => (A s).det) (detTangent (A t) B) t := by
  simp only [detTangent, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  apply HasDerivAt.fun_sum
  intro σ _
  exact (HasDerivAt.fun_finsetProd (fun i _ => h (σ i) i)).const_mul _

lemma affine_deriv {n : ℕ} (A B : Mat n) (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun s => (A + (s - t) • B) i j) (B i j) t := by
  change HasDerivAt (fun s => A i j + (s - t) * B i j) (B i j) t
  simpa using (((hasDerivAt_id t).sub_const t).mul_const (B i j)).const_add (A i j)

end OMA.X_mo_429367

open OMA.X_mo_429367
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_429367.main := by
  intro n A B t hd
  let L := (X : Polynomial ℝ) • B.map C + (A t).map C
  let P := L.det
  have he (u : ℝ) : P.eval u = (A t + u • B).det := by
    change (evalRingHom u) (L.det) = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    change (X * C (B i j) + C (A t i j)).eval u = A t i j + u * B i j
    rw [eval_add, eval_mul, eval_X, eval_C, eval_C, add_comm]
  refine ⟨P, he, coeff_det_X_add_C_zero B (A t), ?_, ?_⟩
  · have h₁ := determinant_hasDerivAt A B t hd
    have h₂ := determinant_hasDerivAt (fun s => A t + (s - t) • B) B t (affine_deriv (A t) B t)
    simp only [sub_self, zero_smul, add_zero] at h₂
    have hp : HasDerivAt (fun s => P.eval (s - t)) (P.derivative.eval 0) t := by
      have hi : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
      simpa only [Function.comp_def, sub_self, mul_one] using
        (P.hasDerivAt (t - t)).comp t (h := fun s => s - t) hi
    simp only [he] at hp
    have hh : P.derivative.eval 0 = deriv (fun s => (A s).det) t :=
      hp.deriv.symm.trans (h₂.deriv.trans h₁.deriv.symm)
    rw [← hh, ← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  · simpa [P, L] using coeff_det_X_add_C_card B (A t)
