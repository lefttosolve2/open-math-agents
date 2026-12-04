import OMAStatements.S_mo_424042

theorem OMA.solution : type_of% @OMA.S_mo_424042.main := by
  intro n u v w hu hv hw hsum
  have hid : (∑ i, ((u i + v i + w i)^2 + ((u i-v i)^2+(v i-w i)^2+(w i-u i)^2))) =
      ∑ i, (3*(u i)^2 + 3*(v i)^2 + 3*(w i)^2) := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hd : (∑ i, ((u i-v i)^2+(v i-w i)^2+(w i-u i)^2)) = 0 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hu, hv, hw, hsum] at hid
    simp only [Finset.sum_add_distrib]
    nlinarith
  have hnon : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (u i-v i)^2+(v i-w i)^2+(w i-u i)^2 := by
    intros
    positivity
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hd
  constructor <;> funext i
  · have hi := hz i (Finset.mem_univ i)
    nlinarith [sq_nonneg (u i-v i), sq_nonneg (v i-w i), sq_nonneg (w i-u i)]
  · have hi := hz i (Finset.mem_univ i)
    nlinarith [sq_nonneg (u i-v i), sq_nonneg (v i-w i), sq_nonneg (w i-u i)]