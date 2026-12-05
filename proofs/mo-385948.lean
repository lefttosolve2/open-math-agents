import OMAStatements.S_mo_385948

open OMA.S_mo_385948

theorem OMA.solution : type_of% @OMA.S_mo_385948.main := by
  intro p n _ _ A B _ _
  constructor
  · intro h s
    have := h (fun j => if j ∈ s then 1 else 0) (fun j => if j ∈ s then 0 else 1)
    convert this using 2
    ext i j
    simp only [mixedColumns, Matrix.add_apply, Matrix.mul_diagonal]
    split_ifs <;> simp
  · intro h l m
    simp only [Matrix.permanent, Matrix.add_apply, Matrix.mul_diagonal]
    simp_rw [Finset.prod_add]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    have ht := h t
    simp only [Matrix.permanent] at ht
    calc ∑ σ : Equiv.Perm (Fin n), (∏ i ∈ t, A (σ i) i * l i) * ∏ i ∈ Finset.univ \ t, B (σ i) i * m i
        = (∏ i ∈ t, l i) * (∏ i ∈ Finset.univ \ t, m i) *
            ∑ σ : Equiv.Perm (Fin n), ∏ i, mixedColumns A B t (σ i) i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp only [mixedColumns]
          rw [Finset.prod_ite, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [show Finset.univ.filter (fun i => i ∉ t) = Finset.univ \ t by ext; simp]
          ring
      _ = 0 := by rw [ht, mul_zero]
