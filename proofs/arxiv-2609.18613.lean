import OMAStatements.S_arxiv_2609_18613

open Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_18613.main := by
  intro β₁ β₂ hβ₁ hβ₂
  let p : ℝ := β₁ - 1
  let q : ℝ := β₂ - 1
  have hp : 0 < p := sub_pos.mpr hβ₁
  have hpq : p < q := sub_lt_sub_right hβ₂ 1
  have hq : 0 < q := hp.trans hpq
  have hlarge : ∀ᶠ N : ℝ in atTop, 1 ≤ N ∧
      30 ≤ N ^ p ∧ 30 ≤ N ^ q ∧ 30 ≤ N ^ (q - p) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop hp).eventually_ge_atTop 30,
      (tendsto_rpow_atTop hq).eventually_ge_atTop 30,
      (tendsto_rpow_atTop (sub_pos.mpr hpq)).eventually_ge_atTop 30] with N hN hx hy hgap
    exact ⟨hN, hx, hy, hgap⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hlarge
  refine ⟨N₀, (hN₀ N₀ le_rfl).1, ?_⟩
  intro N hN a ha
  obtain ⟨hN1, hx, hy, hgap⟩ := hN₀ N hN
  have hNpos : 0 < N := zero_lt_one.trans_le hN1
  let x : ℝ := N ^ p
  let y : ℝ := N ^ q
  change 30 ≤ x at hx
  change 30 ≤ y at hy
  have hx₀ : 0 ≤ x := by linarith only [hx]
  have hy₀ : 0 ≤ y := by linarith only [hy]
  have hy_eq : y = x * N ^ (q - p) := by
    dsimp only [x, y]
    rw [← Real.rpow_add hNpos, add_sub_cancel]
  have hxy : 30 * x ≤ y := by
    rw [hy_eq, mul_comm 30 x]
    exact mul_le_mul_of_nonneg_left hgap hx₀
  have hfactor :
      (9 / 10 : ℝ) * (x * y * y) ≤ (x - 1) * (y - 1) * (y - x) := by
    have hx' : (29 / 30 : ℝ) * x ≤ x - 1 := by linarith only [hx]
    have hy' : (29 / 30 : ℝ) * y ≤ y - 1 := by linarith only [hy]
    have hxy' : (29 / 30 : ℝ) * y ≤ y - x := by linarith only [hxy]
    calc
      (9 / 10 : ℝ) * (x * y * y) ≤ ((29 / 30 : ℝ) * (29 / 30) * (29 / 30)) *
          (x * y * y) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (mul_nonneg hx₀ hy₀) hy₀)
      _ = ((29 / 30 : ℝ) * x) * ((29 / 30) * y) * ((29 / 30) * y) := by ring
      _ ≤ (x - 1) * (y - 1) * (y - x) := by
        have hx₁ : 0 ≤ x - 1 := by linarith only [hx]
        have hy₁ : 0 ≤ y - 1 := by linarith only [hy]
        gcongr
  change (9 / 10 : ℝ) * (β₁ * β₂ * (N * a) ^ p * (N * N * a) ^ q) ≤
    (!![1, 1, 1;
      β₁ * a ^ p, β₁ * (N * a) ^ p, β₁ * (N * N * a) ^ p;
      β₂ * a ^ q, β₂ * (N * a) ^ q, β₂ * (N * N * a) ^ q] : Matrix (Fin 3) (Fin 3) ℝ).det
  simp only [Real.mul_rpow hNpos.le ha.le,
    Real.mul_rpow (mul_nonneg hNpos.le hNpos.le) ha.le,
    Real.mul_rpow hNpos.le hNpos.le]
  let c : ℝ := β₁ * β₂ * a ^ p * a ^ q
  have hβ₁pos : 0 < β₁ := zero_lt_one.trans hβ₁
  have hβ₂pos : 0 < β₂ := hβ₁pos.trans hβ₂
  have hc : 0 ≤ c := by positivity
  calc
    (9 / 10 : ℝ) * (β₁ * β₂ * (x * a ^ p) * (y * y * a ^ q)) =
        c * ((9 / 10 : ℝ) * (x * y * y)) := by
      dsimp only [c]
      ring
    _ ≤ c * ((x - 1) * (y - 1) * (y - x)) := mul_le_mul_of_nonneg_left hfactor hc
    _ = _ := by
      simp [Matrix.det_fin_three, c]
      ring
