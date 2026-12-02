import OMAStatements.S_mo_452101

theorem OMA.solution : type_of% @OMA.S_mo_452101.main := by
  have haux : ∀ x y : ℂ, 1 < ‖x‖ → 1 < ‖y‖ → ‖y‖ < ‖x‖ →
      Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
    intro x y hx hy hlt
    set r : ℝ := ‖x‖
    set s : ℝ := ‖y‖
    set q : ℝ := s / r
    have hr0 : 0 < r := by linarith
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := (div_lt_one hr0).mpr hlt
    have h1q : 0 < 1 - q := by linarith
    have hr_inv : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
    have hgeom : Summable (fun i : ℕ => (1 / (r * (1 - q))) * (r⁻¹) ^ i) :=
      (summable_geometric_of_lt_one (by positivity) hr_inv).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hgeom
    rw [norm_div, norm_one]
    have hden_lb : r ^ (i + 1) * (1 - q) ≤ ‖x ^ (i + 1) - y ^ (i + 1)‖ := by
      have htri : r ^ (i + 1) - s ^ (i + 1) ≤ ‖x ^ (i + 1) - y ^ (i + 1)‖ := by
        simpa [r, s, norm_pow] using norm_sub_norm_le (x ^ (i + 1)) (y ^ (i + 1))
      have hqpow : q ^ (i + 1) ≤ q := by
        rw [pow_succ']
        have hle1 : q ^ i ≤ 1 := pow_le_one₀ hq0 (le_of_lt hq1)
        nlinarith
      have heq : r ^ (i + 1) - s ^ (i + 1) = r ^ (i + 1) * (1 - q ^ (i + 1)) := by
        dsimp only [q]
        rw [div_pow]
        have hrn : r ^ (i + 1) ≠ 0 := by positivity
        field_simp
      have hrp : 0 < r ^ (i + 1) := by positivity
      nlinarith
    have hden_pos : 0 < r ^ (i + 1) * (1 - q) := by positivity
    calc 1 / ‖x ^ (i + 1) - y ^ (i + 1)‖
        ≤ 1 / (r ^ (i + 1) * (1 - q)) := one_div_le_one_div_of_le hden_pos hden_lb
      _ = (1 / (r * (1 - q))) * (r⁻¹) ^ i := by
          rw [pow_succ', inv_pow]
          have hrn : r ^ i ≠ 0 := by positivity
          have hrne : r ≠ 0 := ne_of_gt hr0
          have h1qne : 1 - q ≠ 0 := ne_of_gt h1q
          field_simp
  intro x y hx hy hne
  have habs : Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · convert haux y x hy hx hlt using 1
      ext i
      rw [norm_div, norm_div, norm_sub_rev]
    · exact haux x y hx hy hgt
  exact ⟨habs.of_norm, habs⟩
