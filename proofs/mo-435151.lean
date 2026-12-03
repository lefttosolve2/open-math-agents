import OMAStatements.S_mo_435151

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_435151.main := by
  intro k n x S
  constructor
  · rintro ⟨u,hu,hle⟩
    have hnz : ∃ j, u j ≠ 0 := by
      by_contra! h
      simp [h] at hu
    obtain ⟨j,hj⟩ := hnz
    refine ⟨j, fun l => u l / |u j|, ?_, ?_⟩
    · change u j / |u j| = 1 ∨ u j / |u j| = -1
      rcases lt_or_gt_of_ne hj with h | h
      · right
        rw [abs_of_neg h, div_neg, div_self hj]
      · left
        rw [abs_of_pos h, div_self hj]
    · intro i hi
      simp_rw [div_eq_mul_inv, mul_right_comm (u _) _ (x i _), ← sum_mul]
      exact mul_nonneg (hle i hi) (inv_nonneg.mpr (abs_nonneg _))
  · rintro ⟨j,v,hj,hv⟩
    let t := ∑ l, v l ^ 2
    have ht : 0 < t :=
      sum_pos' (fun i _ => sq_nonneg (v i)) ⟨j, mem_univ _, by rcases hj with h|h <;> norm_num [h]⟩
    let r := Real.sqrt t
    have hr : 0 < r := Real.sqrt_pos.mpr ht
    refine ⟨fun l => v l/r, ?_, ?_⟩
    · simp_rw [div_pow, ← sum_div]
      rw [show r^2 = t from Real.sq_sqrt ht.le]
      exact div_self ht.ne'
    · intro i hi
      simp_rw [div_eq_mul_inv, mul_right_comm (v _) _ (x i _), ← sum_mul]
      exact mul_nonneg (hv i hi) (inv_nonneg.mpr hr.le)
