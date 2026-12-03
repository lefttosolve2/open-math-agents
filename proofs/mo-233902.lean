import OMAStatements.S_mo_233902

theorem OMA.solution : type_of% @OMA.S_mo_233902.main := by
  intro x y w v t hxy hw hv
  have habs : |y - x| = y - x := abs_of_nonneg (sub_nonneg.mpr hxy)
  have hdist : y - x ≤ |t - x| + |t - y| := by
    calc
      y - x = |y - x| := habs.symm
      _ ≤ |y - t| + |t - x| := abs_sub_le y t x
      _ = |t - x| + |t - y| := by rw [abs_sub_comm y t, add_comm]
  refine ⟨?_, ?_, ?_⟩
  · calc
      min w v * (y - x) ≤ min w v * (|t - x| + |t - y|) :=
        mul_le_mul_of_nonneg_left hdist (le_min hw hv)
      _ = min w v * |t - x| + min w v * |t - y| := mul_add _ _ _
      _ ≤ w * |t - x| + v * |t - y| :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left w v) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right w v) (abs_nonneg _))
  · intro hvw
    simp [min_eq_right hvw, abs_sub_comm x y, habs]
  · intro hwv
    simp [min_eq_left hwv, habs]
