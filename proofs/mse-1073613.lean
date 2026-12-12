import OMAStatements.S_mse_1073613
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1073613.main := by
  intro f r hr hf hd a b ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn
      (fun x _ => (hf x).differentiableWithinAt)
    rw [ha, hb, div_self (sub_ne_zero.mpr (ne_of_gt h))] at hc
    have h2 := hd c
    rw [hc, abs_one] at h2
    linarith
  · obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn
      (fun x _ => (hf x).differentiableWithinAt)
    rw [ha, hb, div_self (sub_ne_zero.mpr (ne_of_gt h))] at hc
    have h2 := hd c
    rw [hc, abs_one] at h2
    linarith
