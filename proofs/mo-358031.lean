import OMAStatements.S_mo_358031
import Mathlib

open OMA.S_mo_358031

private theorem matrixType_pos {f : (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (hf : MatrixType f) : 0 < f (fun _ => 1) 0 := by
  obtain ⟨n, a, b, _, he⟩ := hf
  rw [he]
  let M : Matrix (Fin 1) (Fin 1) ℝ := ∑ i, b i (fun _ => 1) • a i
  change 0 < (NormedSpace.exp M).mulVec (fun _ => 1) 0
  have hdiag : M = Matrix.diagonal (fun _ => M 0 0) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [hdiag, Matrix.exp_diagonal]
  rw [Matrix.mulVec_diagonal, Pi.coe_exp, ← Real.exp_eq_exp_ℝ, mul_one]
  exact Real.exp_pos (M 0 0)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358031.main) := by
  intro h
  let x : Fin 1 → ℝ := fun _ => 1
  obtain ⟨f, _, hf, hc⟩ := h 1 (fun x => -x) (fun x => -x)
    (by fun_prop) (by fun_prop) (by intro y; simp) (by intro y; simp) (by simp)
    {x} isCompact_singleton 0 1 zero_lt_one
  have hbound := hc x (Set.mem_singleton x) 0 le_rfl
  have hle := ContinuousMultilinearMap.le_opNorm
    (iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 (fun x => -x) x)
    (fun _ => 0)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    sub_apply, iteratedFDeriv_zero_apply] at hle
  have ht := hle.trans_lt hbound
  have ht0 := (norm_le_pi_norm (f x - -x) 0).trans_lt ht
  change ‖f x 0 - (-1 : ℝ)‖ < 1 at ht0
  have hpos := matrixType_pos hf
  change 0 < f x 0 at hpos
  rw [Real.norm_eq_abs] at ht0
  linarith [le_abs_self (f x 0 - (-1 : ℝ))]
