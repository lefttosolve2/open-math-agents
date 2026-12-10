import OMAStatements.S_mo_376827

open OMA.S_mo_376827

namespace OMA.P_mo_376827

noncomputable def rowZero : Submodule ℂ Sl3 where
  carrier := {x | ∀ j : Fin 3, x.val 2 j = 0}
  zero_mem' := by intro j; rfl
  add_mem' := by
    intro x y hx hy j
    change x.val 2 j + y.val 2 j = 0
    rw [hx j, hy j, add_zero]
  smul_mem' := by
    intro c x hx j
    change c * x.val 2 j = 0
    rw [hx j, mul_zero]

lemma ad_val (a x : Sl3) (i j : Fin 3) :
    (ad a x).val i j =
      (a.val * x.val) i j - (x.val * a.val) i j := rfl

lemma demazure_row (x : Sl3) (hx : x ∈ demazureModule) :
    ∀ j : Fin 3, x.val 2 j = 0 := by
  have hle : demazureModule ≤ rowZero := by
    apply sInf_le
    refine ⟨?_, ?_, ?_⟩
    · intro j
      change extremal.val 2 j = 0
      simp [extremal, Matrix.single_apply]
    · intro y hy j
      change ∀ k : Fin 3, y.val 2 k = 0 at hy
      change (ad e1 y).val 2 j = 0
      rw [ad_val]
      fin_cases j <;>
        norm_num [e1, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, hy, Fin.ext_iff]
    · intro y hy j
      change ∀ k : Fin 3, y.val 2 k = 0 at hy
      change (ad e2 y).val 2 j = 0
      rw [ad_val]
      fin_cases j <;>
        norm_num [e2, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, hy, Fin.ext_iff]
  exact hle hx

lemma offdiag (x : Sl3) (h : ad h1 x = 0) (i j : Fin 3) (hij : i ≠ j) :
    x.val i j = 0 := by
  have hh := congrArg (fun z : Sl3 => z.val i j) h
  change (ad h1 x).val i j = 0 at hh
  rw [ad_val] at hh
  fin_cases i <;> fin_cases j
  all_goals try (exact (hij rfl).elim)
  all_goals norm_num [h1, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply,
      Matrix.sub_apply, Fin.ext_iff] at hh
  all_goals first
    | change x.val 0 1 = 0
    | change x.val 0 2 = 0
    | change x.val 1 0 = 0
    | change x.val 1 2 = 0
    | change x.val 2 0 = 0
    | change x.val 2 1 = 0
  all_goals first | exact hh | linear_combination hh | linear_combination -hh |
      linear_combination (1 / 2 : ℂ) * hh | linear_combination (-1 / 2 : ℂ) * hh

lemma diag_eq (x : Sl3) (h : ad e2 x = 0) :
    x.val 1 1 = x.val 2 2 := by
  have hh := congrArg (fun z : Sl3 => z.val 1 2) h
  change (ad e2 x).val 1 2 = 0 at hh
  rw [ad_val] at hh
  norm_num [e2, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply] at hh
  linear_combination -hh

lemma module_zero : moduleMultiplicity = 0 := by
  unfold moduleMultiplicity
  rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  intro x hx
  rcases hx with ⟨⟨hd, hh1, hh2⟩, he1, he2⟩
  have row := demazure_row x hd
  have hfirst : ad h1 x = 0 := hh1
  have hsecond : ad e2 x = 0 := he2
  have d2 : x.val 2 2 = 0 := row 2
  have d1 : x.val 1 1 = 0 := (diag_eq x hsecond).trans d2
  have tr : Matrix.trace x.val = 0 := x.property
  have d0 : x.val 0 0 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three, d1, d2] using tr
  apply Subtype.ext
  ext i j
  change x.val i j = 0
  by_cases hij : i = j
  · subst j
    fin_cases i <;> assumption
  · exact offdiag x hfirst i j hij

end OMA.P_mo_376827

theorem OMA.solution : type_of% @OMA.S_mo_376827.main := by
  refine ⟨OMA.P_mo_376827.module_zero, ?_⟩
  decide +kernel
