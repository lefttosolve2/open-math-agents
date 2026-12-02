import OMAStatements.S_mse_2069657

theorem OMA.solution : type_of% @OMA.S_mse_2069657.main := by
  constructor
  · intro a j ha h
    have h' : (1 : ℝ) = (j / 432) * (a * (1 - a)) := (div_eq_iff ha).mp h
    have hj : j ≠ 0 := by
      intro hz
      rw [hz] at h'
      norm_num at h'
    apply (eq_div_iff hj).2
    linear_combination 1728 * h'
  · intro k hk
    let s := Real.sqrt (4 * k ^ 2 - 1728 ^ 2)
    have hr : 0 ≤ 4 * k ^ 2 - 1728 ^ 2 := by
      nlinarith [sq_nonneg (k + 864)]
    have hs : s ^ 2 = 4 * k ^ 2 - 1728 ^ 2 := Real.sq_sqrt hr
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hsl : s < -2 * k := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s - 2 * k by linarith)]
    change 0 < -(2*k+s)/1728 ∧
      (-(2*k+s)/1728)^2+(k/432)*(-(2*k+s)/1728)+1=0 ∧
      -(2*k+s)/1728+(-(2*k+s)/1728)⁻¹ = -k/432
    set x : ℝ := -(2*k+s)/1728 with hx
    have hx0 : 0 < x := by rw [hx]; linarith
    have hq : x ^ 2 + (k / 432) * x + 1 = 0 := by
      rw [hx]
      linear_combination hs / 2985984
    refine ⟨hx0, hq, ?_⟩
    have hInv : x⁻¹ = -k / 432 - x := by
      rw [← one_div, div_eq_iff hx0.ne']
      nlinarith
    rw [hInv]
    ring
