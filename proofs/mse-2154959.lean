import OMAStatements.S_mse_2154959
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2154959.main := by
  intro a b hb hab h1 h2
  have h2' : Summable (fun n => (a n / b n) ^ 2) := by simpa only [div_pow] using h2
  have ht := h1.tendsto_cofinite_zero
  have hev : ∀ᶠ n in Filter.cofinite, -(1 / 2 : ℝ) < a n / b n ∧ a n / b n < 1 / 2 :=
    (ht.eventually (lt_mem_nhds (by norm_num))).and (ht.eventually (gt_mem_nhds (by norm_num)))
  have hs : Summable (fun n => (a n / b n) ^ 2 / (1 + a n / b n)) := by
    refine Summable.of_norm_bounded_eventually (h2'.mul_left 2) ?_
    filter_upwards [hev] with n hn
    obtain ⟨hl, hr⟩ := hn
    have hp : (1 / 2 : ℝ) < 1 + a n / b n := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + a n / b n),
      abs_of_nonneg (sq_nonneg _), div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg (a n / b n)) (show 0 ≤ 1 + 2 * (a n / b n) by linarith)]
  refine (h1.sub hs).congr (fun n => ?_)
  have hbn := hb n
  have hsn : b n + a n ≠ 0 := by
    intro h
    apply hab n
    rw [add_comm (a n), h, mul_zero]
  have h1x : 1 + a n / b n ≠ 0 := by
    rw [one_add_div hbn]
    exact div_ne_zero hsn hbn
  field_simp
  ring
