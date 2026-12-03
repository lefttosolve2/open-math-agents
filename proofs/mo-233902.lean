import OMAStatements.S_mo_233902

namespace OMA.P_mo_233902
open OMA.S_mo_233902

theorem solution : ∀ (x y w v t : ℝ), x ≤ y → 0 ≤ w → 0 ≤ v →
    min w v * (y-x) ≤ w*|t-x| + v*|t-y| ∧
    (v ≤ w → w*|x-x| + v*|x-y| = min w v*(y-x)) ∧
    (w ≤ v → w*|y-x| + v*|y-y| = min w v*(y-x)) := by
  intro x y w v t hxy hw hv
  refine ⟨?_, ?_, ?_⟩
  · have htri : y - x ≤ |t - x| + |t - y| := by
      have h1 : y - x ≤ |y - x| := le_abs_self _
      have h2 : |y - x| = |(t - x) - (t - y)| := by congr 1; ring
      have h3 : |(t - x) - (t - y)| ≤ |t - x| + |t - y| := abs_sub _ _
      linarith
    have hmw : min w v ≤ w := min_le_left w v
    have hmv : min w v ≤ v := min_le_right w v
    have hm0 : 0 ≤ min w v := le_min hw hv
    nlinarith [abs_nonneg (t - x), abs_nonneg (t - y)]
  · intro hvw
    rw [min_eq_right hvw, sub_self, abs_zero, mul_zero, zero_add,
        abs_of_nonpos (by linarith)]
    ring
  · intro hwv
    rw [min_eq_left hwv, sub_self, abs_zero, mul_zero, add_zero,
        abs_of_nonneg (by linarith)]

end OMA.P_mo_233902

theorem OMA.solution : type_of% @OMA.S_mo_233902.main := OMA.P_mo_233902.solution
