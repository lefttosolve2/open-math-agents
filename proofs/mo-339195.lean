import OMAStatements.S_mo_339195
import Mathlib

namespace OMA.P_mo_339195

private lemma hasDerivAt_det {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (M' : Matrix (Fin n) (Fin n) ℂ) (y : ℝ)
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) y) :
    HasDerivAt (fun t => (M t).det) ((M y).adjugate * M').trace y := by
  have hdet : (fun t => (M t).det) =
      fun t => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M t (σ i) i := by
    ext t
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  have h1 : HasDerivAt
      (fun t => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M t (σ i) i)
      (∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∑ k : Fin n, (∏ i ∈ Finset.univ.erase k, M y (σ i) i) * M' (σ k) k) y := by
    refine HasDerivAt.fun_sum fun σ _ => ?_
    refine HasDerivAt.const_mul _ ?_
    simpa only [smul_eq_mul] using HasDerivAt.fun_finsetProd fun i _ => hM (σ i) i
  convert h1 using 1
  calc
    ((M y).adjugate * M').trace
        = ∑ k : Fin n, (M y).adjugate.mulVec (fun r => M' r k) k := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    _ = ∑ k : Fin n, ((M y).updateCol k (fun r => M' r k)).det := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    _ = ∑ k : Fin n, ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ((∏ i ∈ Finset.univ.erase k, M y (σ i) i) * M' (σ k) k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Units.smul_def, zsmul_eq_mul]
          congr 1
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun i hi => ?_
            have hik : i ≠ k := Finset.ne_of_mem_erase hi
            simp [hik]
          · simp
    _ = ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∑ k : Fin n, (∏ i ∈ Finset.univ.erase k, M y (σ i) i) * M' (σ k) k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]

private lemma trace_adjugate_commutator {n : ℕ} (M A : Matrix (Fin n) (Fin n) ℂ) :
    (M.adjugate * (M * A - A * M)).trace = 0 := by
  rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, Matrix.adjugate_mul,
    ← Matrix.mul_assoc M.adjugate A M, Matrix.trace_mul_comm (M.adjugate * A) M,
    ← Matrix.mul_assoc M M.adjugate A, Matrix.mul_adjugate, sub_self]

end OMA.P_mo_339195

theorem OMA.solution : type_of% @OMA.S_mo_339195.main := by
  intro n X A hX y₁ hy₁ y₂ hy₂
  refine Polynomial.funext fun z => ?_
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
  let M : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => Matrix.scalar (Fin n) z - X t
  let f : ℝ → ℂ := fun t => (M t).det
  change f y₁ = f y₂
  have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt f 0 y := by
    intro y hy
    have hcomm : M y * A y - A y * M y = A y * X y - X y * A y := by
      simp only [M, Matrix.sub_mul, Matrix.mul_sub, Matrix.scalar_apply]
      ext a b
      simp [sub_eq_add_neg]
      ring
    have hM : ∀ i j, HasDerivAt (fun t => M t i j) ((M y * A y - A y * M y) i j) y := by
      intro i j
      have hsub : HasDerivAt (fun t => Matrix.scalar (Fin n) z i j - X t i j)
          (0 - (-(A y * X y - X y * A y) i j)) y :=
        (hasDerivAt_const y (Matrix.scalar (Fin n) z i j)).sub (hX y hy i j)
      rw [hcomm]
      simpa only [M, Matrix.sub_apply, zero_sub, neg_neg] using hsub
    have hd := OMA.P_mo_339195.hasDerivAt_det M (M y * A y - A y * M y) y hM
    rwa [OMA.P_mo_339195.trace_adjugate_commutator] at hd
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun y hy => (hderiv y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hderiv y hy).deriv)
    hy₁ hy₂
