import OMAStatements.S_arxiv_1808_03373

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_03373.main := by
  intro ι active source internal x xNext service arrivals turn h_src h_int h_arr h_turn h_upd
  have h_quad : (∑ j ∈ active, xNext j ^ 2) - ∑ j ∈ active, x j ^ 2 =
      (∑ j ∈ active, (xNext j - x j) ^ 2) + 2 * ∑ j ∈ active, x j * (xNext j - x j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h_quad]
  congr 2
  have h_inner : ∑ j ∈ active, x j * (xNext j - x j) =
      (∑ j ∈ active, -(service j * x j)) +
        (∑ j ∈ active, ∑ i ∈ active, service i * (x j * turn i j)) +
        ∑ j ∈ active, x j * arrivals j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h_upd' : x j * (xNext j - x j) =
        -(service j * x j) + x j * ∑ i ∈ active, turn i j * service i + x j * arrivals j := by
      rw [h_upd j hj]
      ring
    rw [h_upd', Finset.mul_sum]
    have h_sum_eq : ∑ i ∈ active, x j * (turn i j * service i) =
        ∑ i ∈ active, service i * (x j * turn i j) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [h_sum_eq]
  rw [h_inner]
  have h_arr_sum : ∑ j ∈ active, x j * arrivals j = ∑ j ∈ source, x j * arrivals j := by
    symm
    refine Finset.sum_subset h_src fun j _ hj_not => ?_
    rw [h_arr j hj_not, mul_zero]
  have h_double : ∑ j ∈ active, ∑ i ∈ active, service i * (x j * turn i j) =
      ∑ i ∈ active, service i * ∑ j ∈ internal, x j * turn i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    symm
    refine Finset.sum_subset h_int fun j hj_act hj_not => ?_
    rw [h_turn i j hj_act hj_not, mul_zero]
  rw [h_arr_sum, h_double]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
