import OMAStatements.S_mo_233902

theorem OMA.solution : type_of% @OMA.S_mo_233902.main := by
  intro x y w v t hxy hw hv
  refine ⟨?_, ?_, ?_⟩
  · have htri : y - x ≤ |t - x| + |t - y| := by
      have h1 : y - x = (t - x) + (y - t) := by ring
      have h2 : |y - t| = |t - y| := abs_sub_comm y t
      calc
        y - x = (t - x) + (y - t) := h1
        _ ≤ |t - x| + |y - t| := add_le_add (le_abs_self _) (le_abs_self _)
        _ = |t - x| + |t - y| := by rw [h2]
    have hm : 0 ≤ min w v := le_min hw hv
    calc
      min w v * (y - x) ≤ min w v * (|t - x| + |t - y|) :=
        mul_le_mul_of_nonneg_left htri hm
      _ = min w v * |t - x| + min w v * |t - y| := mul_add _ _ _
      _ ≤ w * |t - x| + v * |t - y| :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left w v) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right w v) (abs_nonneg _))
  · intro hvw
    rw [sub_self, abs_zero, mul_zero, zero_add, abs_sub_comm, abs_of_nonneg (by linarith),
      min_eq_right hvw]
  · intro hwv
    rw [sub_self, abs_zero, mul_zero, add_zero, abs_of_nonneg (by linarith), min_eq_left hwv]
