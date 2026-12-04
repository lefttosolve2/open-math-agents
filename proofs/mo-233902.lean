import OMAStatements.S_mo_233902

theorem OMA.solution : type_of% @OMA.S_mo_233902.main := by
  intro x y w v t hxy hw hv
  have hgap : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hdist : y - x ≤ |t - x| + |t - y| := calc
    y - x = |x - y| := by rw [abs_sub_comm x y, abs_of_nonneg hgap]
    _ ≤ |t - x| + |t - y| := by
      simpa only [abs_sub_comm x t] using abs_sub_le x t y
  refine ⟨?_, ?_, ?_⟩
  · calc
      min w v * (y - x) ≤ min w v * (|t - x| + |t - y|) :=
        mul_le_mul_of_nonneg_left hdist (le_min hw hv)
      _ = min w v * |t - x| + min w v * |t - y| := mul_add _ _ _
      _ ≤ w * |t - x| + v * |t - y| :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left w v) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right w v) (abs_nonneg _))
  · intro hvw
    rw [min_eq_right hvw, sub_self, abs_zero, mul_zero, zero_add,
      abs_sub_comm x y, abs_of_nonneg hgap]
  · intro hwv
    rw [min_eq_left hwv, sub_self, abs_zero, mul_zero, add_zero, abs_of_nonneg hgap]
