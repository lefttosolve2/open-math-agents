import OMAStatements.S_mo_457167

namespace B6mo457167

open OMA.S_mo_457167

noncomputable def cst (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : C(I01, I01) :=
  ContinuousMap.const _ ⟨a, h0, h1⟩

noncomputable def fam : Fin 3 → C(I01, I01) :=
  ![cst 1 (by norm_num) (by norm_num), cst (2/10) (by norm_num) (by norm_num),
    cst (1/10) (by norm_num) (by norm_num)]

theorem fam_val (i : Fin 3) (x : I01) :
    ((fam i x : I01) : ℝ) = ![(1:ℝ), 2/10, 1/10] i := by
  fin_cases i <;> simp [fam, cst]

theorem fam_inj : Function.Injective fam := by
  intro i j hij
  have h := congrArg (fun g => ((g ⟨0, by norm_num, by norm_num⟩ : I01) : ℝ)) hij
  simp only [fam_val] at h
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at h

theorem fam_max (i j : Fin 3) : ∃ k, ∀ x, max (fam i x : ℝ) (fam j x) = fam k x := by
  refine ⟨min i j, fun x => ?_⟩
  simp only [fam_val]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

end B6mo457167

theorem OMA.solution : type_of% @OMA.S_mo_457167.main := by
  intro h
  obtain ⟨x, hx⟩ := h 3 B6mo457167.fam (by norm_num) B6mo457167.fam_inj B6mo457167.fam_max
  have := hx 0 2
  simp [Fin.sum_univ_three, B6mo457167.fam_val] at this
  norm_num at this
