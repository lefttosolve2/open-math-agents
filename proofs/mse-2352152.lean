import OMAStatements.S_mse_2352152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2352152.main := by
  intro a b hp hs
  have hd2 : Filter.Tendsto (fun n => (a n + b n) ^ 2 - 4 * (a n * b n)) Filter.atTop (nhds 0) := by
    convert (hs.pow 2).sub (hp.const_mul 4) using 2
    norm_num
  have hd : Filter.Tendsto (fun n => a n - b n) Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm (a := fun n => Real.sqrt ((a n + b n) ^ 2 - 4 * (a n * b n)))
    · intro n
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      apply le_of_eq
      congr 1
      ring
    · have h' := hd2.sqrt
      rw [Real.sqrt_zero] at h'
      exact h'
  constructor
  · have h1 : Filter.Tendsto (fun n => ((a n + b n) + (a n - b n)) / 2) Filter.atTop (nhds ((2 + 0) / 2)) :=
      (hs.add hd).div_const 2
    have e : (fun n => ((a n + b n) + (a n - b n)) / 2) = a := by
      funext n
      ring
    rw [e] at h1
    norm_num at h1
    exact h1
  · have h1 : Filter.Tendsto (fun n => ((a n + b n) - (a n - b n)) / 2) Filter.atTop (nhds ((2 - 0) / 2)) :=
      (hs.sub hd).div_const 2
    have e : (fun n => ((a n + b n) - (a n - b n)) / 2) = b := by
      funext n
      ring
    rw [e] at h1
    norm_num at h1
    exact h1
