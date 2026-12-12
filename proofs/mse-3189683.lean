import OMAStatements.S_mse_3189683
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3189683.main := by
  intro x h0 hs
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (1 + Real.sqrt 5) / 2 := ⟨_, rfl⟩
  rw [← hg]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg 5
  have hs2 : 2 < Real.sqrt 5 := by nlinarith
  have hg1 : 1 < g := by rw [hg]; linarith
  have hg0 : 0 < g := by linarith
  have hgsq : g ^ 2 = g + 1 := by rw [hg]; linear_combination h5 / 4
  have hpos : ∀ n, 1 ≤ x n := by
    intro n
    induction n with
    | zero => exact h0.ge
    | succ n ih =>
      rw [hs n]
      have : 0 < 1 / x n := one_div_pos.mpr (by linarith)
      linarith
  have key : ∀ n, |g - x n| ≤ 1 / g ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      have e : g - 1 = 1 / g := by
        rw [eq_div_iff hg0.ne']
        nlinarith [hgsq]
      rw [h0, e, abs_of_pos (one_div_pos.mpr hg0)]
      norm_num
    | succ n ih =>
      rw [hs n]
      have hxn := hpos n
      have hx0 : 0 < x n := by linarith
      have hinv : 1 / x n * x n = 1 := by field_simp
      have e : g - (1 + 1 / x n) = (x n - g) / (g * x n) := by
        rw [eq_div_iff (mul_pos hg0 hx0).ne']
        linear_combination (x n) * hgsq - g * hinv
      rw [e, abs_div, abs_of_pos (mul_pos hg0 hx0), div_le_iff₀ (mul_pos hg0 hx0)]
      have hgne : g ≠ 0 := hg0.ne'
      have e2 : 1 / g ^ (n + 1 + 1) * (g * x n) = x n * (1 / g ^ (n + 1)) := by
        rw [pow_succ]
        first | (field_simp; ring) | field_simp
      rw [e2]
      have ih' : |x n - g| ≤ 1 / g ^ (n + 1) := by rw [abs_sub_comm]; exact ih
      have hp : 0 ≤ 1 / g ^ (n + 1) := (one_div_pos.mpr (pow_pos hg0 _)).le
      have := le_mul_of_one_le_left hp hxn
      linarith
  refine ⟨key, ?_⟩
  have ht : Filter.Tendsto (fun n : ℕ => 1 / g ^ (n + 1)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (1 / g) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (one_div_pos.mpr hg0).le ((div_lt_one hg0).mpr hg1)
    have h2 := h1.comp (Filter.tendsto_add_atTop_nat 1)
    convert h2 using 1
    funext n
    rw [Function.comp_apply, one_div_pow]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs, abs_sub_comm]; exact key n) ht
