import OMAStatements.S_mse_264156
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_264156.main := by
  intro p q m hp hq hm0 hm1
  have hs : 0 < p + q := by linarith
  have hsm : 0 < (p + q) ^ m := Real.rpow_pos_of_pos hs m
  have h1 : p / (p + q) ≤ p ^ m / (p + q) ^ m := by
    have h := Real.rpow_le_rpow_of_exponent_ge (div_pos hp hs) (by rw [div_le_one hs]; linarith) hm1
    rwa [Real.rpow_one, Real.div_rpow hp.le hs.le] at h
  have h2 : q / (p + q) ≤ q ^ m / (p + q) ^ m := by
    have h := Real.rpow_le_rpow_of_exponent_ge (div_pos hq hs) (by rw [div_le_one hs]; linarith) hm1
    rwa [Real.rpow_one, Real.div_rpow hq.le hs.le] at h
  have h3 : p / (p + q) + q / (p + q) = 1 := by rw [← add_div, div_self hs.ne']
  have h4 : 1 ≤ (p ^ m + q ^ m) / (p + q) ^ m := by
    rw [add_div]
    linarith
  rwa [le_div_iff₀ hsm, one_mul] at h4
