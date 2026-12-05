import OMAStatements.S_mo_303976

namespace Counterexample_mo_303976

open Matrix OMA.S_mo_303976

private def J1 : M 2 ℝ := !![0, -1; 1, 0]
private noncomputable def J2 : M 2 ℝ := !![0, -2; (1 / 2 : ℝ), 0]

private noncomputable def emb1 : ℂ →ₐ[ℝ] M 2 ℝ where
  toFun z := z.re • (1 : M 2 ℝ) + z.im • J1
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J1]
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J1, Matrix.mul_apply] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J1]
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J1] <;> ring
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J1, Algebra.algebraMap_eq_smul_one]

private noncomputable def emb2 : ℂ →ₐ[ℝ] M 2 ℝ where
  toFun z := z.re • (1 : M 2 ℝ) + z.im • J2
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J2]
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J2, Matrix.mul_apply] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J2]
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J2] <;> ring
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J2, Algebra.algebraMap_eq_smul_one]

private lemma det_ne_zero_of_unit (g : (M 2 ℝ)ˣ) : (g : M 2 ℝ).det ≠ 0 := by
  intro h0
  have h1 : ((g * g⁻¹ : (M 2 ℝ)ˣ) : M 2 ℝ).det = 1 := by simp
  rw [Units.val_mul, Matrix.det_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma det_pos_of_mem_aut1 {g : (M 2 ℝ)ˣ}
    (hg : g ∈ OMA.S_mo_303976.aut (Set.range emb1)) : 0 < (g : M 2 ℝ).det := by
  have hJ1 : J1 ∈ Set.range emb1 := ⟨Complex.I, by simp [emb1]⟩
  have hcomm : Commute (g : M 2 ℝ) J1 := hg J1 hJ1
  have h00 : ((g : M 2 ℝ) * J1) 0 0 = (J1 * (g : M 2 ℝ)) 0 0 :=
    congrArg (fun m => m 0 0) hcomm.eq
  have h01 : ((g : M 2 ℝ) * J1) 0 1 = (J1 * (g : M 2 ℝ)) 0 1 :=
    congrArg (fun m => m 0 1) hcomm.eq
  simp [J1, Matrix.mul_apply] at h00 h01
  have hdet_nonneg : 0 ≤ (g : M 2 ℝ).det := by
    have hdet : (g : M 2 ℝ).det = (g : M 2 ℝ) 1 1 ^ 2 + (g : M 2 ℝ) 1 0 ^ 2 := by
      rw [Matrix.det_fin_two, h00, h01]; ring
    rw [hdet]
    positivity
  exact lt_of_le_of_ne hdet_nonneg (Ne.symm (det_ne_zero_of_unit g))

private lemma det_pos_of_mem_aut2 {g : (M 2 ℝ)ˣ}
    (hg : g ∈ OMA.S_mo_303976.aut (Set.range emb2)) : 0 < (g : M 2 ℝ).det := by
  have hJ2 : J2 ∈ Set.range emb2 := ⟨Complex.I, by simp [emb2]⟩
  have hcomm : Commute (g : M 2 ℝ) J2 := hg J2 hJ2
  have h00 : ((g : M 2 ℝ) * J2) 0 0 = (J2 * (g : M 2 ℝ)) 0 0 :=
    congrArg (fun m => m 0 0) hcomm.eq
  have h01 : ((g : M 2 ℝ) * J2) 0 1 = (J2 * (g : M 2 ℝ)) 0 1 :=
    congrArg (fun m => m 0 1) hcomm.eq
  simp [J2, Matrix.mul_apply] at h00 h01
  have hdet_nonneg : 0 ≤ (g : M 2 ℝ).det := by
    have h00' : (g : M 2 ℝ) 0 1 = -4 * (g : M 2 ℝ) 1 0 := by linarith
    have h01' : (g : M 2 ℝ) 0 0 = (g : M 2 ℝ) 1 1 := by linarith
    have hdet : (g : M 2 ℝ).det = (g : M 2 ℝ) 1 1 ^ 2 + 4 * (g : M 2 ℝ) 1 0 ^ 2 := by
      rw [Matrix.det_fin_two, h00', h01']; ring
    rw [hdet]
    positivity
  exact lt_of_le_of_ne hdet_nonneg (Ne.symm (det_ne_zero_of_unit g))

private def diagInv : (M 2 ℝ)ˣ where
  val := !![1, 0; 0, -1]
  inv := !![1, 0; 0, -1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

end Counterexample_mo_303976

open Matrix OMA.S_mo_303976 Counterexample_mo_303976 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303976.main) := by
  intro h
  have heq := h 2 ℝ ℂ ℂ emb1 emb2
  have hmem_inter : diagInv ∈ OMA.S_mo_303976.aut (Set.range emb1 ∩ Set.range emb2) := by
    intro x hx
    rcases hx with ⟨⟨z, rfl⟩, ⟨w, hw⟩⟩
    have h01 : (emb1 z) 0 1 = (emb2 w) 0 1 := (congrArg (fun m => m 0 1) hw).symm
    have h10 : (emb1 z) 1 0 = (emb2 w) 1 0 := (congrArg (fun m => m 1 0) hw).symm
    simp [emb1, emb2, J1, J2] at h01 h10
    have hzim : z.im = 0 := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [emb1, J1, diagInv, hzim, Matrix.mul_apply] <;> ring
  rw [← heq] at hmem_inter
  have hdet_pos : 0 < (diagInv : M 2 ℝ).det := by
    rw [Subgroup.sup_eq_closure] at hmem_inter
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hmem_inter
    · intro x hx
      rcases hx with hx1 | hx2
      · exact det_pos_of_mem_aut1 hx1
      · exact det_pos_of_mem_aut2 hx2
    · simp
    · intro x y _ _ hx hy
      rw [Units.val_mul, Matrix.det_mul]
      exact mul_pos hx hy
    · intro x _ hx
      have h1 : ((x⁻¹ * x : (M 2 ℝ)ˣ) : M 2 ℝ).det = 1 := by simp
      rw [Units.val_mul, Matrix.det_mul] at h1
      nlinarith
  have hdet_neg : (diagInv : M 2 ℝ).det = -1 := by
    simp [diagInv, Matrix.det_fin_two]
  linarith
