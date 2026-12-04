import OMAStatements.S_arxiv_2609_18613

open OMA.S_arxiv_2609_18613 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_18613.main := by
  intro β₁ β₂ hβ₁ hββ
  set p : ℝ := β₁ - 1 with hp_def
  set q : ℝ := β₂ - 1 with hq_def
  have hp_pos : 0 < p := by simp [hp_def]; linarith
  have hpq : p < q := by simp [hp_def, hq_def]; linarith
  have hq_pos : 0 < q := lt_trans hp_pos hpq
  have hqmp_pos : 0 < q - p := by linarith
  have hβ₁_pos : 0 < β₁ := by linarith
  have hβ₂_pos : 0 < β₂ := by linarith
  set δ : ℝ := min p (q - p) with hδ_def
  have hδ_pos : 0 < δ := lt_min hp_pos hqmp_pos
  have hδ_le_p : δ ≤ p := min_le_left _ _
  have hδ_le_qmp : δ ≤ q - p := min_le_right _ _
  set N₀ : ℝ := (30 : ℝ) ^ (1 / δ) with hN₀_def
  have h30_pos : (0 : ℝ) < 30 := by norm_num
  have h30_ge_1 : (1 : ℝ) ≤ 30 := by norm_num
  have hN₀_ge_1 : (1 : ℝ) ≤ N₀ := by
    simp only [hN₀_def]
    exact Real.one_le_rpow h30_ge_1 (by positivity)
  refine ⟨N₀, hN₀_ge_1, ?_⟩
  intro N hN a ha
  have hN_pos : 0 < N := lt_of_lt_of_le (by linarith : (0:ℝ) < 1) (le_trans hN₀_ge_1 hN)
  have hN_ge_1 : 1 ≤ N := le_trans hN₀_ge_1 hN
  have hNδ_ge : (30 : ℝ) ≤ N ^ δ := by
    have h1 : N₀ ^ δ = 30 := by
      simp only [hN₀_def]
      rw [← Real.rpow_mul h30_pos.le]
      rw [one_div, inv_mul_cancel₀ hδ_pos.ne']
      exact Real.rpow_one _
    rw [← h1]
    exact Real.rpow_le_rpow (Real.rpow_nonneg h30_pos.le _) hN hδ_pos.le
  set u : ℝ := N ^ p with hu_def
  set v : ℝ := N ^ q with hv_def
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hN_pos p
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hN_pos q
  have hu_ge_30 : (30 : ℝ) ≤ u := by
    calc (30:ℝ) ≤ N ^ δ := hNδ_ge
      _ ≤ N ^ p := Real.rpow_le_rpow_of_exponent_le hN_ge_1 hδ_le_p
  have hv_ge_30 : (30 : ℝ) ≤ v := by
    calc (30:ℝ) ≤ N ^ p := hu_ge_30
      _ ≤ N ^ q := Real.rpow_le_rpow_of_exponent_le hN_ge_1 hpq.le
  have hNqmp_ge : (30 : ℝ) ≤ N ^ (q - p) := by
    calc (30:ℝ) ≤ N ^ δ := hNδ_ge
      _ ≤ N ^ (q - p) := Real.rpow_le_rpow_of_exponent_le hN_ge_1 hδ_le_qmp
  have hNqp : N ^ (q - p) = v / u := by
    rw [Real.rpow_sub hN_pos, hu_def, hv_def]
  have hvu_ratio : (30 : ℝ) ≤ v / u := by rw [← hNqp]; exact hNqmp_ge
  have hvu_ineq : 30 * u ≤ v := by
    rw [le_div_iff₀ hu_pos] at hvu_ratio
    linarith
  set aP : ℝ := a ^ p with haP_def
  set aQ : ℝ := a ^ q with haQ_def
  have haP_pos : 0 < aP := Real.rpow_pos_of_pos ha p
  have haQ_pos : 0 < aQ := Real.rpow_pos_of_pos ha q
  have hNa_p : (N * a) ^ p = u * aP := by
    rw [Real.mul_rpow hN_pos.le ha.le]
  have hNa_q : (N * a) ^ q = v * aQ := by
    rw [Real.mul_rpow hN_pos.le ha.le]
  have hN2 : (N * N) ^ p = u * u := by
    rw [Real.mul_rpow hN_pos.le hN_pos.le]
  have hN2q : (N * N) ^ q = v * v := by
    rw [Real.mul_rpow hN_pos.le hN_pos.le]
  have hNNa_p : (N * N * a) ^ p = u * u * aP := by
    rw [Real.mul_rpow (by positivity) ha.le, hN2]
  have hNNa_q : (N * N * a) ^ q = v * v * aQ := by
    rw [Real.mul_rpow (by positivity) ha.le, hN2q]
  have det_eq : (linearization β₁ β₂ a (N * a) (N * N * a)).det =
      β₁ * β₂ *
        ((N * a) ^ p * (N * N * a) ^ q - (N * N * a) ^ p * (N * a) ^ q
         - a ^ p * (N * N * a) ^ q + (N * N * a) ^ p * a ^ q
         + a ^ p * (N * a) ^ q - (N * a) ^ p * a ^ q) := by
    rw [show p = β₁ - 1 from hp_def, show q = β₂ - 1 from hq_def]
    simp [linearization, Matrix.det_fin_three]
    ring
  rw [det_eq, hNa_p, hNa_q, hNNa_p, hNNa_q, ← haP_def, ← haQ_def]
  have factored : (u * aP) * (v * v * aQ) - (u * u * aP) * (v * aQ) - aP * (v * v * aQ)
      + (u * u * aP) * aQ + aP * (v * aQ) - (u * aP) * aQ
      = aP * aQ * ((u - 1) * (v - 1) * (v - u)) := by ring
  rw [factored]
  have hu_ge_1 : (1 : ℝ) ≤ u := by linarith
  have hv_ge_1 : (1 : ℝ) ≤ v := by linarith
  have hv_ge_u : u ≤ v := by linarith
  have key : (9 / 10 : ℝ) * (u * v * v) ≤ (u - 1) * (v - 1) * (v - u) := by
    have h1u : 1 / u ≤ 1 / 30 := by
      rw [div_le_div_iff₀ hu_pos (by norm_num : (0:ℝ) < 30)]; linarith
    have h1v : 1 / v ≤ 1 / 30 := by
      rw [div_le_div_iff₀ hv_pos (by norm_num : (0:ℝ) < 30)]; linarith
    have huv : u / v ≤ 1 / 30 := by
      rw [div_le_div_iff₀ hv_pos (by norm_num : (0:ℝ) < 30)]; linarith
    have hprod : (9 / 10 : ℝ) ≤ (1 - 1/u) * (1 - 1/v) * (1 - u/v) := by
      have h_uv_nn : 0 ≤ 1 - u/v := by
        have : u / v ≤ 1 := by rw [div_le_one hv_pos]; exact hv_ge_u
        linarith
      have step1 : 1 - 1/u - 1/v ≤ (1 - 1/u) * (1 - 1/v) := by
        have heq : (1 - 1/u) * (1 - 1/v) = 1 - 1/u - 1/v + (1/u) * (1/v) := by ring
        rw [heq]
        have : 0 ≤ (1 / u) * (1 / v) := by positivity
        linarith
      have step2 : (1 - 1/u - 1/v) * (1 - u/v) ≤ (1 - 1/u) * (1 - 1/v) * (1 - u/v) :=
        mul_le_mul_of_nonneg_right step1 h_uv_nn
      have step3 : 1 - 1/u - 1/v - u/v ≤ (1 - 1/u - 1/v) * (1 - u/v) := by
        have heq : (1 - 1/u - 1/v) * (1 - u/v) = 1 - 1/u - 1/v - u/v + (1/u + 1/v) * (u/v) := by
          ring
        rw [heq]
        have : 0 ≤ (1/u + 1/v) * (u/v) := by positivity
        linarith
      have hcomb : 1 - 1/u - 1/v - u/v ≤ (1 - 1/u) * (1 - 1/v) * (1 - u/v) := le_trans step3 step2
      linarith
    have hid : (u - 1) * (v - 1) * (v - u) = u * v * v * ((1 - 1/u) * (1 - 1/v) * (1 - u/v)) := by
      field_simp
    rw [hid]
    have huv2_pos : 0 < u * v * v := by positivity
    have := mul_le_mul_of_nonneg_left hprod huv2_pos.le
    linarith
  have hcoeff_pos : 0 < β₁ * β₂ * aP * aQ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left key hcoeff_pos.le, hcoeff_pos]
