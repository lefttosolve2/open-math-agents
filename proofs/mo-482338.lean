import OMAStatements.S_mo_482338
import Mathlib

theorem hsin482338 (x : ℝ) (n : ℕ) (a : ℤ) :
    |Real.sin (n * Real.pi * x)| = |Real.sin (Real.pi * (n * x - a))| := by
  have : (n : ℝ) * Real.pi * x = Real.pi * (n * x - a) + a * Real.pi := by ring
  rw [this, Real.sin_add_int_mul_pi, abs_mul]
  simp

theorem bound482338 (x c : ℝ) (hc : 0 < c)
    (H : ∀ (q : ℕ), 0 < q → ∀ a : ℤ, c ≤ (q : ℝ) ^ 2 * |x - (a : ℝ) / q|) (n : ℕ) :
    |OMA.S_mo_482338.term x n| ≤ (1 / (2 * c)) * (1 / (n : ℝ) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [OMA.S_mo_482338.term]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hq := H n hn (round ((n : ℝ) * x))
  set a := round ((n : ℝ) * x) with ha
  have hy : |(n : ℝ) * x - a| ≤ 1 / 2 := abs_sub_round _
  have e1 : (n : ℝ) ^ 2 * |x - (a : ℝ) / n| = n * |(n : ℝ) * x - a| := by
    have : (n : ℝ) * x - a = n * (x - a / n) := by field_simp
    rw [this, abs_mul, abs_of_pos hnr]; ring
  rw [e1] at hq
  have hs : 2 * |(n : ℝ) * x - a| ≤ |Real.sin (n * Real.pi * x)| := by
    rw [hsin482338 x n a]
    have hb : |Real.pi * ((n : ℝ) * x - a)| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    have := Real.mul_abs_le_abs_sin hb
    rw [abs_mul, abs_of_pos Real.pi_pos] at this
    have e : 2 / Real.pi * (Real.pi * |(n : ℝ) * x - a|) = 2 * |(n : ℝ) * x - a| := by
      field_simp
    linarith
  have hS : 2 * c * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 * |Real.sin (n * Real.pi * x)| := by
    have h3 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hs h3]
  have hpos : 0 < 2 * c * (n : ℝ) ^ 2 := by positivity
  unfold OMA.S_mo_482338.term
  rw [abs_div, abs_one, abs_mul, abs_pow, abs_of_pos hnr]
  calc 1 / ((n : ℝ) ^ 3 * |Real.sin (n * Real.pi * x)|) ≤ 1 / (2 * c * (n : ℝ) ^ 2) :=
        one_div_le_one_div_of_le hpos hS
    _ = (1 / (2 * c)) * (1 / (n : ℝ) ^ 2) := by field_simp

theorem part2_482338 (x : ℝ) (hL : Liouville x) :
    ¬ Summable (OMA.S_mo_482338.term x) := by
  intro hS
  have ht := hS.tendsto_atTop_zero
  have h1 : ∀ᶠ b : ℕ in Filter.atTop, |OMA.S_mo_482338.term x b| < 1 := by
    have := ht.norm
    simp only [norm_zero, Real.norm_eq_abs] at this
    exact this.eventually (gt_mem_nhds one_pos)
  obtain ⟨b, ⟨a, hne, hlt⟩, hb1, hb4⟩ :=
    ((hL.frequently_exists_num 5).and_eventually (h1.and (Filter.eventually_ge_atTop 4))).exists
  have hbr : (4 : ℝ) ≤ b := by exact_mod_cast hb4
  have hb0 : (0 : ℝ) < b := by linarith
  have hsne : Real.sin (b * Real.pi * x) ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    have hb' : b ≠ 0 := by omega
    apply (hL.irrational.natCast_mul hb').ne_int k
    have : (k : ℝ) * Real.pi = (b * x) * Real.pi := by rw [hk]; ring
    exact (mul_right_cancel₀ Real.pi_pos.ne' this).symm
  have hspos : 0 < |Real.sin (b * Real.pi * x)| := abs_pos.mpr hsne
  have hP : 0 < (b : ℝ) ^ 3 * |Real.sin (b * Real.pi * x)| := by positivity
  have hb1' : 1 < (b : ℝ) ^ 3 * |Real.sin (b * Real.pi * x)| := by
    unfold OMA.S_mo_482338.term at hb1
    rw [abs_div, abs_one, abs_mul, abs_pow, abs_of_pos hb0] at hb1
    exact (div_lt_one hP).mp hb1
  set d := |x - (a : ℝ) / b| with hd
  have e2 : d * (b : ℝ) ^ 5 < 1 := by
    have h5 : (0 : ℝ) < (b : ℝ) ^ 5 := by positivity
    have := (lt_div_iff₀ h5).mp hlt
    linarith
  have e1 : |Real.sin (b * Real.pi * x)| ≤ Real.pi * (b * d) := by
    rw [hsin482338 x b a]
    refine (Real.abs_sin_le_abs).trans (le_of_eq ?_)
    have : (b : ℝ) * x - a = b * (x - a / b) := by field_simp
    rw [this, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hb0]
  have hd0 : 0 ≤ d := abs_nonneg _
  have hb3 : (0 : ℝ) ≤ (b : ℝ) ^ 3 := by positivity
  have e3 : (b : ℝ) ^ 3 * |Real.sin (b * Real.pi * x)| ≤ Real.pi * ((b : ℝ) ^ 4 * d) := by
    have := mul_le_mul_of_nonneg_left e1 hb3
    nlinarith
  have e4 : 4 * ((b : ℝ) ^ 4 * d) ≤ d * (b : ℝ) ^ 5 := by
    have : (0 : ℝ) ≤ (b : ℝ) ^ 4 * d := by positivity
    nlinarith
  have e5 : (b : ℝ) ^ 4 * d < 1 / 4 := by linarith
  have e6 : Real.pi * ((b : ℝ) ^ 4 * d) < 1 := by
    have := Real.pi_lt_four
    have h0 : (0 : ℝ) ≤ (b : ℝ) ^ 4 * d := by positivity
    nlinarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_482338.main := by
  intro x
  refine ⟨fun ⟨c, hc, H⟩ => ?_, part2_482338 x⟩
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (bound482338 x c hc H) ?_
  exact (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _
