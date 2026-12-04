import OMAStatements.S_mo_385948

open OMA.S_mo_385948 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_385948.main := by
  intro p n _ _ A B _ _
  constructor
  · intro h s
    have e : A * diagonal (fun j => if j ∈ s then 1 else 0) +
        B * diagonal (fun j => if j ∈ s then 0 else 1) = mixedColumns A B s := by
      ext i j
      simp only [Matrix.add_apply, mul_diagonal, mixedColumns]
      split_ifs with hj <;> simp [hj]
    rw [← e]
    exact h _ _
  · intro h l m
    unfold permanent
    have key : ∀ σ : Equiv.Perm (Fin n), ∏ i, (A * diagonal l + B * diagonal m) (σ i) i =
        ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
          ((∏ i ∈ t, l i) * ∏ i ∈ Finset.univ \ t, m i) *
            ∏ i, mixedColumns A B t (σ i) i := by
      intro σ
      simp only [Matrix.add_apply, mul_diagonal]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [mixedColumns]
      rw [Finset.prod_ite, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have h1 : Finset.univ.filter (fun i => i ∈ t) = t := by ext; simp
      have h2 : Finset.univ.filter (fun i => i ∉ t) = Finset.univ \ t := by ext; simp
      rw [h1, h2]
      ring
    rw [Finset.sum_congr rfl fun σ _ => key σ, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro t _
    rw [← Finset.mul_sum]
    have := h t
    unfold permanent at this
    rw [this, mul_zero]
