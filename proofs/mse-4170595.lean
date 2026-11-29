import OMAStatements.S_mse_4170595

theorem OMA.solution : type_of% @OMA.S_mse_4170595.main := by
  intro m a b q hm ha hb hq h
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hx,hy⟩
    have hlt : m*m < a*b := calc
      m*m < a*m := mul_lt_mul_of_pos_right hx hm
      _ ≤ a*b := mul_le_mul_of_nonneg_left hy.le ha.le
    nlinarith
  · intro hx hy
    have hx' : a ≤ m-1 := by omega
    have hy' : b ≤ m-1 := by omega
    have hle : a*b ≤ (m-1)*(m-1) := mul_le_mul hx' hy' (le_of_lt hb) (by omega)
    nlinarith
  · intro hx hqm
    have hneg : (m-a)*(m-b) < 0 := by
      rcases hx with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact mul_neg_of_pos_of_neg (sub_pos.mpr h1) (sub_neg.mpr h2)
      · exact mul_neg_of_neg_of_pos (sub_neg.mpr h2) (sub_pos.mpr h1)
    have hlt : m*(2*m) < m*(a+b+1) := by nlinarith
    exact (mul_lt_mul_iff_right₀ hm).mp hlt