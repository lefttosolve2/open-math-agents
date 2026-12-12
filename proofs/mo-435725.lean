import OMAStatements.S_mo_435725

/-! An edge whose excess cost exceeds the tour's budget cannot occur in either direction. -/

theorem OMA.solution : type_of% @OMA.S_mo_435725.main := by
  intro V _ D hD p hp U u v hgap σ hcost
  classical
  let excess (x : V) := D x (σ x) - (p x + p (σ x))
  have nonneg (x : V) : 0 ≤ excess x := sub_nonneg.mpr (hp x (σ x))
  have total : (∑ x, excess x) = (∑ x, D x (σ x)) - 2 * ∑ x, p x := by
    simp only [excess, Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ p]
    ring
  have bound (x : V) : D x (σ x) - (p x + p (σ x)) ≤ U - 2 * ∑ i, p i := by
    have h := Finset.single_le_sum (f := excess) (fun i _ => nonneg i) (Finset.mem_univ x)
    rw [total] at h
    exact h.trans (sub_le_sub_right hcost _)
  constructor
  · intro h
    have hu := bound u
    rw [h] at hu
    linarith
  · intro h
    have hv := bound v
    rw [h, hD v u] at hv
    linarith
