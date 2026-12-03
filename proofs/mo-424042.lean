import OMAStatements.S_mo_424042

namespace OMA.P_mo_424042
open OMA.S_mo_424042

theorem solution : ∀ (n : ℕ) (u v w : Fin n → ℝ),
    (∑ i, (u i)^2) = 1 → (∑ i, (v i)^2) = 1 → (∑ i, (w i)^2) = 1 →
    (∑ i, (u i + v i + w i)^2) = 9 → u = v ∧ v = w := by
  intro n u v w hu hv hw hsum
  have hzero : ∑ i : Fin n, ((u i - v i) ^ 2 + (v i - w i) ^ 2 + (w i - u i) ^ 2) = 0 := by
    have hpt : ∀ i : Fin n, (u i - v i) ^ 2 + (v i - w i) ^ 2 + (w i - u i) ^ 2 =
        3 * ((u i) ^ 2 + (v i) ^ 2 + (w i) ^ 2) - (u i + v i + w i) ^ 2 := by
      intro i; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hu, hv, hw, hsum]
    norm_num
  have hpt0 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (u i - v i) ^ 2 + (v i - w i) ^ 2 + (w i - u i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hzero
  constructor <;> ext i
  · have hi := hpt0 i (Finset.mem_univ i)
    nlinarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i), sq_nonneg (w i - u i)]
  · have hi := hpt0 i (Finset.mem_univ i)
    nlinarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i), sq_nonneg (w i - u i)]

end OMA.P_mo_424042

theorem OMA.solution : type_of% @OMA.S_mo_424042.main := OMA.P_mo_424042.solution
