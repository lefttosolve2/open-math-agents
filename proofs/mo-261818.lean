import OMAStatements.S_mo_261818

-- φ = (1 + √5)/2 satisfies φ = 1 + 1/φ. All iterates are positive, and from the first step on
-- they are ≥ 1, where |f y - φ| = |y - φ|/(y φ) ≤ |y - φ|/φ. So the distance to φ shrinks
-- geometrically with ratio 1/φ < 1.

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_261818.main := by
  intro x hx
  set φ : ℝ := (1 + Real.sqrt 5) / 2 with hφdef
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h51 : 1 < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hφ1 : 1 < φ := by rw [hφdef]; linarith
  have hφ0 : 0 < φ := by linarith
  have hφ : φ * φ = φ + 1 := by rw [hφdef]; nlinarith
  set g : ℝ → ℝ := fun y => 1 + 1 / y with hg
  set a : ℕ → ℝ := fun n => g^[n] x with ha
  have hsucc : ∀ n, a (n + 1) = 1 + 1 / a n := by
    intro n
    simp only [ha, Function.iterate_succ_apply', hg]
  have hpos : ∀ n, 0 < a n := by
    intro n
    induction n with
    | zero => simpa [ha] using hx
    | succ n ih => rw [hsucc]; positivity
  have hge : ∀ n, 1 ≤ a (n + 1) := by
    intro n
    rw [hsucc]
    have := hpos n
    have : 0 < 1 / a n := by positivity
    linarith
  have key : ∀ y : ℝ, 1 ≤ y → |1 + 1 / y - φ| ≤ |y - φ| / φ := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have e : 1 + 1 / y - φ = (φ - y) / (y * φ) := by
      field_simp
      linear_combination (-y) * hφ
    rw [e, abs_div, abs_of_pos (by positivity : 0 < y * φ), abs_sub_comm]
    apply div_le_div_of_nonneg_left (abs_nonneg _) hφ0
    nlinarith
  set c := |a 1 - φ|
  have bound : ∀ n, |a (n + 1) - φ| ≤ c * (1 / φ) ^ n := by
    intro n
    induction n with
    | zero => simp [c]
    | succ n ih =>
      rw [hsucc]
      calc |1 + 1 / a (n + 1) - φ| ≤ |a (n + 1) - φ| / φ := key _ (hge n)
        _ ≤ c * (1 / φ) ^ n / φ := by gcongr
        _ = c * (1 / φ) ^ (n + 1) := by rw [pow_succ]; ring
  have hr : (1 / φ) < 1 := by rw [div_lt_one hφ0]; exact hφ1
  have hr0 : 0 ≤ 1 / φ := by positivity
  have hlim : Tendsto (fun n => c * (1 / φ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).const_mul c
  have h1 : Tendsto (fun n => a (n + 1)) atTop (𝓝 φ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using bound n) hlim
  exact (tendsto_add_atTop_iff_nat 1).1 h1
