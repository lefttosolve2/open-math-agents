import OMAStatements.S_mo_484915

namespace OMA.Counter
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
lemma adj_adj (a : M) : a.adjugate.adjugate = a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
noncomputable def s : M ≃+* Mᵐᵒᵖ where
  toFun a := MulOpposite.op a.adjugate
  invFun a := (MulOpposite.unop a).adjugate
  left_inv := adj_adj
  right_inv a := by apply MulOpposite.unop_injective; exact adj_adj _
  map_mul' a b := by
    apply MulOpposite.unop_injective
    exact Matrix.adjugate_mul_distrib a b
  map_add' a b := by
    apply MulOpposite.unop_injective
    change (a + b).adjugate = a.adjugate + b.adjugate
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, neg_add_rev, add_comm]
lemma fixed (a : M) (ha : a.adjugate = a) (hi : a * a = a) : a = 0 ∨ a = 1 := by
  have h00 := congrArg (fun x : M => x 0 0) ha
  have h01 := congrArg (fun x : M => x 0 1) ha
  have h10 := congrArg (fun x : M => x 1 0) ha
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01 h10
  have z01 : a 0 1 = 0 := by linear_combination (-1 / 2 : ℂ) * h01
  have z10 : a 1 0 = 0 := by linear_combination (-1 / 2 : ℂ) * h10
  have hh := congrArg (fun x : M => x 0 0) hi
  simp [Matrix.mul_apply, Fin.sum_univ_two, z01, z10] at hh
  have cases : a 0 0 = 0 ∨ a 0 0 = 1 := by
    have : a 0 0 * (a 0 0 - 1) = 0 := by linear_combination hh
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases cases with h | h
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h, z01, z10, h00]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [h, z01, z10, h00]
end OMA.Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484915.main) := by
  intro H
  have outside : ∃ z : ℂ, (∀ d : ℂ, z * d = d * z) ∧ z ∉ Set.range (algebraMap ℝ ℂ) := by
    refine ⟨Complex.I, fun d => mul_comm _ _, ?_⟩
    rintro ⟨r, hr⟩
    have := congrArg Complex.im hr
    norm_num at this
  obtain ⟨t, e, ht, hk, he⟩ := H ℝ ℂ (RingEquiv.refl ℝ) (fun x => rfl) outside 2 (by decide) OMA.Counter.s OMA.Counter.adj_adj (by
    intro k
    change (algebraMap ℝ OMA.Counter.M k).adjugate = algebraMap ℝ OMA.Counter.M k
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.algebraMap_matrix_apply])
  let p : OMA.Counter.M := !![1, 0; 0, 0]
  let a := e.symm p
  have ea : e a = p := e.apply_symm_apply p
  have haf : a.adjugate = a := by
    apply e.injective
    ext i j
    have h := he a i j
    change e a.adjugate i j = MulOpposite.unop (t (e a j i)) at h
    rw [h, ea]
    fin_cases i <;> fin_cases j <;> simp [p]
  have hai : a * a = a := by
    apply e.injective
    rw [map_mul, ea]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, p]
  rcases OMA.Counter.fixed a haf hai with hz | ho
  · have hp : p = 0 := by rw [← ea, hz, map_zero]
    have := congrArg (fun x : OMA.Counter.M => x 0 0) hp
    norm_num [p] at this
  · have hp : p = 1 := by rw [← ea, ho, map_one]
    have := congrArg (fun x : OMA.Counter.M => x 1 1) hp
    norm_num [p, Matrix.one_apply] at this
