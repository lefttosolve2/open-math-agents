import OMAStatements.S_mo_261818

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_261818.main := by
  intro x hx
  set φ : ℝ := (1 + Real.sqrt 5) / 2 with hφdef
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hφ1 : 1 < φ := by rw [hφdef]; linarith
  have hφ0 : 0 < φ := by linarith
  have hφeq : φ * φ = φ + 1 := by rw [hφdef]; nlinarith
  set g : ℝ → ℝ := fun y => 1 + 1 / y with hg
  have gpos : ∀ y, 0 < y → 0 < g y := fun y hy => by simp only [hg]; positivity
  have pos : ∀ n, 0 < g^[n] x := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact gpos _ ih
  have ge1 : ∀ n, 1 ≤ g^[n + 1] x := by
    intro n
    rw [Function.iterate_succ_apply']
    simp only [hg]
    have := pos n
    have : 0 < 1 / g^[n] x := by positivity
    linarith
  have step : ∀ y, 1 ≤ y → |g y - φ| ≤ |y - φ| / φ := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have e : g y - φ = (φ - y) / (y * φ) := by
      simp only [hg]
      field_simp
      nlinarith [hφeq]
    rw [e, abs_div, abs_of_pos (by positivity : 0 < y * φ), abs_sub_comm]
    apply div_le_div_of_nonneg_left (abs_nonneg _) hφ0
    nlinarith
  set e : ℕ → ℝ := fun n => |g^[n + 1] x - φ| with he
  have erec : ∀ n, e n ≤ e 0 * (1 / φ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : e (n + 1) ≤ e n / φ := by
        simp only [he]
        rw [show n + 1 + 1 = (n + 1) + 1 by ring, Function.iterate_succ_apply' g (n + 1)]
        exact step _ (ge1 n)
      calc e (n + 1) ≤ e n / φ := h1
        _ ≤ e 0 * (1 / φ) ^ n / φ := by gcongr
        _ = e 0 * (1 / φ) ^ (n + 1) := by rw [pow_succ]; ring
  have hlim : Tendsto e atTop (𝓝 0) := by
    have hq : Tendsto (fun n : ℕ => e 0 * (1 / φ) ^ n) atTop (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / φ)
        (by rw [div_lt_one hφ0]; exact hφ1)
      simpa using this.const_mul (e 0)
    exact squeeze_zero (fun n => abs_nonneg _) erec hq
  have h2 : Tendsto (fun n => g^[n + 1] x) atTop (𝓝 φ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [he, Real.norm_eq_abs] using hlim
  exact (tendsto_add_atTop_iff_nat 1).mp h2
