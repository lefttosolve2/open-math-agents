import OMAStatements.S_mo_233902
open OMA.S_mo_233902
namespace OMAAux_S_mo_233902

theorem main_aux : ∀ (x y w v t : ℝ), x ≤ y → 0 ≤ w → 0 ≤ v →
    min w v * (y-x) ≤ w*|t-x| + v*|t-y| ∧
    (v ≤ w → w*|x-x| + v*|x-y| = min w v*(y-x)) ∧
    (w ≤ v → w*|y-x| + v*|y-y| = min w v*(y-x))  := by
  intro x y w v t hxy hw hv
  have e : |x - y| = y - x := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  have e' : |y - x| = y - x := by rw [abs_of_nonneg (by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : y - x ≤ |t - x| + |t - y| := by
      have := le_abs_self (t - x)
      have := neg_le_abs (t - y)
      linarith
    have hm : 0 ≤ min w v := le_min hw hv
    calc min w v * (y - x) ≤ min w v * (|t - x| + |t - y|) := mul_le_mul_of_nonneg_left h1 hm
      _ = min w v * |t - x| + min w v * |t - y| := by ring
      _ ≤ w * |t - x| + v * |t - y| := add_le_add
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
  · intro h
    rw [min_eq_right h, e]
    simp
  · intro h
    rw [min_eq_left h, e']
    simp
end OMAAux_S_mo_233902

theorem OMA.solution : type_of% @OMA.S_mo_233902.main := by exact @OMAAux_S_mo_233902.main_aux
