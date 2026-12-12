import OMAStatements.S_mse_2075464
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2075464.main := by
  have main : ∀ a b : ℝ, 0 < b → b < a → Filter.Tendsto (fun n : ℕ => (a ^ n - b ^ n) / (a ^ n + b ^ n)) Filter.atTop (nhds 1) := by
    intro a b hb hab
    have ha : 0 < a := by linarith
    have hr : Filter.Tendsto (fun n : ℕ => (b / a) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb.le ha.le) (by rw [div_lt_one ha]; exact hab)
    have h1 : Filter.Tendsto (fun n : ℕ => (1 - (b / a) ^ n) / (1 + (b / a) ^ n)) Filter.atTop (nhds ((1 - 0) / (1 + 0))) :=
      (tendsto_const_nhds.sub hr).div (tendsto_const_nhds.add hr) (by norm_num)
    have e : ((1 : ℝ) - 0) / (1 + 0) = 1 := by norm_num
    rw [e] at h1
    refine h1.congr (fun n => ?_)
    have hn : a ^ n ≠ 0 := (pow_pos ha n).ne'
    have hd : a ^ n + b ^ n ≠ 0 := (add_pos (pow_pos ha n) (pow_pos hb n)).ne'
    rw [div_pow]
    first
    | (field_simp; done)
    | (field_simp; ring)
    | (rw [div_eq_div_iff (by positivity) hd]; field_simp; ring)
  intro a b ha hb
  refine ⟨fun hab => main a b hb hab, fun hab => ?_, fun hab => ?_⟩
  · subst hab
    simp only [sub_self, zero_div]
    exact tendsto_const_nhds
  · have h := (main b a ha hab).neg
    refine h.congr (fun n => ?_)
    ring
