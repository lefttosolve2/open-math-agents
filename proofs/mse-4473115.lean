import OMAStatements.S_mse_4473115
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4473115.main := by
  have hmain : ∀ x : ℝ, 0 < x → x < 1 → ⌊Real.sin x / x⌋ = 0 := by
    intro x h0 h1
    rw [Int.floor_eq_zero_iff, Set.mem_Ico]
    constructor
    · exact (div_pos (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_gt_three])) h0).le
    · rw [div_lt_one h0]
      exact Real.sin_lt h0
  have hball : Set.Ioo (-1 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) {0}ᶜ :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hball, self_mem_nhdsWithin] with x hx hx0
  have hx0' : x ≠ 0 := hx0
  show (0 : ℝ) = ((⌊Real.sin x / x⌋ : ℤ) : ℝ) * Real.cot x
  rcases lt_or_gt_of_ne hx0' with h | h
  · have e : Real.sin x / x = Real.sin (-x) / (-x) := by rw [Real.sin_neg, neg_div_neg_eq]
    rw [e, hmain (-x) (by linarith) (by linarith [hx.1])]
    simp
  · rw [hmain x h hx.2]
    simp
