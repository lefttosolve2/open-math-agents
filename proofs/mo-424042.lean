import OMAStatements.S_mo_424042

theorem OMA.solution : type_of% @OMA.S_mo_424042.main := by
  intro n u v w hu hv hw hsum
  have hzero :
      (∑ i : Fin n, ((u i - v i) ^ 2 + (v i - w i) ^ 2 + (w i - u i) ^ 2)) = 0 := by
    have hid : ∀ i : Fin n,
        (u i - v i) ^ 2 + (v i - w i) ^ 2 + (w i - u i) ^ 2 =
        3 * ((u i) ^ 2 + (v i) ^ 2 + (w i) ^ 2) - (u i + v i + w i) ^ 2 := fun i => by ring
    simp_rw [hid, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hu, hv, hw, hsum]
    norm_num
  have hterm : ∀ i : Fin n, (u i - v i) ^ 2 + (v i - w i) ^ 2 + (w i - u i) ^ 2 = 0 := by
    intro i
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ (u j - v j) ^ 2 + (v j - w j) ^ 2 + (w j - u j) ^ 2 := fun j _ => by positivity
    exact (Finset.sum_eq_zero_iff_of_nonneg hle).mp hzero i (Finset.mem_univ i)
  constructor <;> (ext i; have hi := hterm i; nlinarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i), sq_nonneg (w i - u i)])
