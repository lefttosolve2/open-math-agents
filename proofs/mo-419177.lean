import OMAStatements.S_mo_419177

 theorem OMA.solution : type_of% @OMA.S_mo_419177.main := by
  intro x f c C hx hb
  have he : ∀ᶠ n in Filter.atTop, max C 1 ≤ x n := (Filter.tendsto_atTop.1 hx) _
  filter_upwards [hb, he] with n hfn hn
  have hC : C ≤ x n := le_trans (le_max_left C 1) hn
  have hp : 0 < x n := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (le_trans (le_max_right C 1) hn)
  calc
    f n ≤ C * (x n)^c := hfn
    _ ≤ (x n) * (x n)^c := mul_le_mul_of_nonneg_right hC (le_of_lt (Real.rpow_pos_of_pos hp _))
    _ = (x n)^(c+1) := by rw [Real.rpow_add_one (ne_of_gt hp)]; ring