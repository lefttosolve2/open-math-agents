import OMAStatements.S_mo_303976
import Mathlib
open Matrix OMA.S_mo_303976
private noncomputable def emb (t : ℝ) (ht : t ≠ 0) : ℂ →ₐ[ℝ] M 2 ℝ where
  toFun z := !![z.re, -(t*z.im); z.im/t, z.re]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' a b := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_mul' a b := by rw [Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.mul_re, Complex.mul_im] <;> field_simp <;> ring
  commutes' r := by ext i j; fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]
private def pos : Subgroup (M 2 ℝ)ˣ where
  carrier := {g | 0 < (g : M 2 ℝ).det}
  one_mem' := by simp
  mul_mem' := fun ha hb => by simpa [Matrix.det_mul] using mul_pos ha hb
  inv_mem' := fun {g} hg => by
    have hdet := congrArg Matrix.det (Units.inv_mul g)
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    change 0 < (↑g⁻¹ : M 2 ℝ).det
    change 0 < (g : M 2 ℝ).det at hg
    nlinarith [hg, hdet]
private theorem bound (t : ℝ) (ht : t ≠ 0) : aut (Set.range (emb t ht)) ≤ pos := by
  intro g hg
  let A : M 2 ℝ := g
  have h := hg ((emb t ht) Complex.I) ⟨_, rfl⟩
  change A * !![Complex.I.re, -(t*Complex.I.im); Complex.I.im/t, Complex.I.re] = _ at h
  have p := congrArg (fun B : M 2 ℝ => B 0 0) h
  have q := congrArg (fun B : M 2 ℝ => B 0 1) h
  simp [emb, Matrix.mul_apply, Fin.sum_univ_two, ← show (g : M 2 ℝ) = A from rfl] at p q
  have hn : A.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
  change 0 < A.det
  rw [Matrix.det_fin_two] at hn ⊢
  have hh : A 0 0 = A 1 1 := by apply mul_left_cancel₀ ht; linarith
  field_simp at p
  change A 0 1 = -(t^2 * A 1 0) at p
  rw [hh,p] at hn ⊢
  apply lt_of_le_of_ne _ (Ne.symm hn)
  nlinarith [sq_nonneg (A 1 1), sq_nonneg (t * A 1 0)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303976.main) := by
  intro all
  let e := emb 1 one_ne_zero
  let f := emb 2 (by norm_num)
  let D : M 2 ℝ := !![1,0;0,-1]
  let d := Matrix.GeneralLinearGroup.mkOfDetNeZero D (by norm_num [D, Matrix.det_fin_two])
  have hd : d ∈ aut (Set.range e ∩ Set.range f) := by
    intro B ⟨⟨z,hz⟩,⟨w,hw⟩⟩
    have h := hz.trans hw.symm
    have a := congrArg (fun X : M 2 ℝ => X 0 1) h
    have b := congrArg (fun X : M 2 ℝ => X 1 0) h
    simp [e,f,emb] at a b
    have hi : z.im = 0 := by linarith
    subst B
    change D * !![z.re, -(1*z.im);z.im/1,z.re] = _
    change _ = !![z.re, -(1*z.im);z.im/1,z.re] * D
    simp [hi,D]
  rw [← all 2 ℝ ℂ ℂ e f] at hd
  have h := (sup_le (bound 1 _) (bound 2 _)) hd
  change 0 < D.det at h
  norm_num [D,Matrix.det_fin_two] at h
