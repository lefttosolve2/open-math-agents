import OMAStatements.S_mo_233902

namespace OMA.P_mo_233902

/-- Establishes the two-point weighted-median lower bound and shows equality holds at the heavier weight. -/
theorem solution_main : type_of% @OMA.S_mo_233902.main := by
  intro x y w v t hxy hw hv
  refine ⟨?_, ?_, ?_⟩
  · have hm_nonneg : 0 ≤ min w v := le_min hw hv
    have hmw : min w v ≤ w := min_le_left w v
    have hmv : min w v ≤ v := min_le_right w v
    have htri : y - x ≤ |t - x| + |t - y| := by
      have h1 : t - x ≤ |t - x| := le_abs_self (t - x)
      have h2 : y - t ≤ |t - y| := by
        rw [abs_sub_comm]
        exact le_abs_self (y - t)
      linarith
    calc
      min w v * (y - x) ≤ min w v * (|t - x| + |t - y|) :=
        mul_le_mul_of_nonneg_left htri hm_nonneg
      _ = min w v * |t - x| + min w v * |t - y| := by ring
      _ ≤ w * |t - x| + v * |t - y| :=
        add_le_add (mul_le_mul_of_nonneg_right hmw (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hmv (abs_nonneg _))
  · intro hvw
    rw [sub_self, abs_zero, mul_zero, zero_add, min_eq_right hvw, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
  · intro hwv
    rw [sub_self, abs_zero, mul_zero, add_zero, min_eq_left hwv,
      abs_of_nonneg (sub_nonneg.mpr hxy)]

end OMA.P_mo_233902

theorem OMA.solution : type_of% @OMA.S_mo_233902.main :=
  OMA.P_mo_233902.solution_main
