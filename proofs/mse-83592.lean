import OMAStatements.S_mse_83592
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_83592.main := by
  intro f h0 h1 n hn
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2 : (2 : ℤ) ∣ n - 0 := ⟨k, by omega⟩
    have h := dvd_trans h2 (Polynomial.sub_dvd_eval_sub n 0 f)
    rw [hn, zero_sub, dvd_neg] at h
    exact (Int.not_even_iff_odd.mpr h0) (even_iff_two_dvd.mpr h)
  · have h2 : (2 : ℤ) ∣ n - 1 := ⟨k, by omega⟩
    have h := dvd_trans h2 (Polynomial.sub_dvd_eval_sub n 1 f)
    rw [hn, zero_sub, dvd_neg] at h
    exact (Int.not_even_iff_odd.mpr h1) (even_iff_two_dvd.mpr h)
