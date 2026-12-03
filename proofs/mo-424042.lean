import OMAStatements.S_mo_424042

theorem OMA.solution : type_of% @OMA.S_mo_424042.main := by
  intro n u v w hu hv hw hsum
  have hz : (∑ i, ((u i - v i)^2 + (v i - w i)^2 + (w i - u i)^2)) = 0 := by
    calc
      _ = ∑ i, (3 * ((u i)^2 + (v i)^2 + (w i)^2) - (u i + v i + w i)^2) := by
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
          Finset.sum_add_distrib, hu, hv, hw, hsum]
        norm_num
  have hn (i : Fin n) : 0 ≤ (u i - v i)^2 + (v i - w i)^2 + (w i - u i)^2 := by
    positivity
  have hcoord := (Fintype.sum_eq_zero_iff_of_nonneg hn).mp hz
  have hzero (i : Fin n) : (u i - v i)^2 + (v i - w i)^2 + (w i - u i)^2 = 0 :=
    congrFun hcoord i
  constructor <;> funext i <;> apply sub_eq_zero.mp <;> apply eq_zero_of_pow_eq_zero (n := 2)
  · nlinarith [hzero i, sq_nonneg (u i - v i), sq_nonneg (v i - w i),
      sq_nonneg (w i - u i)]
  · nlinarith [hzero i, sq_nonneg (u i - v i), sq_nonneg (v i - w i),
      sq_nonneg (w i - u i)]
