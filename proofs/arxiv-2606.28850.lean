import OMAStatements.S_arxiv_2606_28850

namespace OMA.P_arxiv_2606_28850

open OMA.S_arxiv_2606_28850 Set Filter
open scoped Topology

theorem solution : type_of% @OMA.S_arxiv_2606_28850.main := by
  intro ω c b p hb hp hcond
  dsimp only
  set a : ℝ := ω - c ^ 2 / 4
  have ha_nonneg : 0 ≤ a := by
    rcases hcond with hpos | ⟨heq, _, _⟩
    · exact hpos.le
    · rw [heq]
  have hp2 : 0 < p + 2 := by linarith
  -- Consider g(t) = turning a b c p t / t^2 = -a * t⁻¹^2 - c/4 + t^2/16 + (2*b/(p+2)) * t^(p-2)
  let g : ℝ → ℝ := fun t =>
    -a / t ^ 2 - c / 4 + t ^ 2 / 16 + (2 * b / (p + 2)) * t ^ (p - 2)
  have hg_eq : ∀ t : ℝ, 0 < t → turning a b c p t = t ^ 2 * g t := by
    intro t ht
    dsimp only [turning, g]
    have hpow : t ^ 2 * t ^ (p - 2) = t ^ p := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]
      congr 1
      norm_num
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
    calc -a - c / 4 * t ^ 2 + t ^ 4 / 16 + 2 * b / (p + 2) * t ^ p
        = -a - c / 4 * t ^ 2 + t ^ 4 / 16 + 2 * b / (p + 2) * (t ^ 2 * t ^ (p - 2)) := by rw [hpow]
      _ = t ^ 2 * (-a / t ^ 2 - c / 4 + t ^ 2 / 16 + 2 * b / (p + 2) * t ^ (p - 2)) := by
          field_simp [ht2]
  have hg_strictMono : StrictMonoOn g (Ioi 0) := by
    intro x hx y hy hxy
    have hx_pos : 0 < x := hx
    have hy_pos : 0 < y := hy
    dsimp only [g]
    have h1 : -a / x ^ 2 ≤ -a / y ^ 2 := by
      have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx_pos.le hxy.le 2
      have hinv : 1 / y ^ 2 ≤ 1 / x ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hx_pos) hsq
      have hmul : a * (1 / y ^ 2) ≤ a * (1 / x ^ 2) := mul_le_mul_of_nonneg_left hinv ha_nonneg
      linarith [show -a / x ^ 2 = -(a * (1 / x ^ 2)) by ring,
                show -a / y ^ 2 = -(a * (1 / y ^ 2)) by ring]
    have h2 : x ^ 2 / 16 < y ^ 2 / 16 := by nlinarith
    have h3 : (2 * b / (p + 2)) * x ^ (p - 2) ≤ (2 * b / (p + 2)) * y ^ (p - 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow hx_pos.le hxy.le (by linarith)
    linarith
  have hg_cont : ContinuousOn g (Ioi 0) := by
    have h1 : ContinuousOn (fun t : ℝ => -a / t ^ 2) (Ioi 0) :=
      continuousOn_const.div (continuousOn_pow 2) (fun t ht => pow_ne_zero 2 (ne_of_gt ht))
    have h2 : ContinuousOn (fun t : ℝ => t ^ 2 / 16) (Ioi 0) :=
      (continuousOn_pow 2).div_const 16
    have h3 : ContinuousOn (fun t : ℝ => (2 * b / (p + 2)) * t ^ (p - 2)) (Ioi 0) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht))
    exact ((h1.sub continuousOn_const).add h2).add h3
  -- Find t₁ > 0 with g t₁ < 0
  have hneg : ∃ t₁ : ℝ, 0 < t₁ ∧ g t₁ < 0 := by
    rcases hcond with ha_pos | ⟨ha0, _, hc_pos⟩
    · -- a > 0: take small t₁ ∈ (0, 1)
      let M : ℝ := |c| / 4 + 1 / 16 + 2 * b / (p + 2) + 1
      have hM_pos : 0 < M := by positivity
      let t₁ : ℝ := min (1 / 2) (Real.sqrt (a / (2 * M)))
      have ht₁_pos : 0 < t₁ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
      have ht₁_le1 : t₁ ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have ht₁_sq : t₁ ^ 2 ≤ a / (2 * M) := by
        have h1 : t₁ ≤ Real.sqrt (a / (2 * M)) := min_le_right _ _
        calc t₁ ^ 2 ≤ (Real.sqrt (a / (2 * M))) ^ 2 := pow_le_pow_left₀ ht₁_pos.le h1 2
          _ = a / (2 * M) := Real.sq_sqrt (by positivity)
      have hpow_le : t₁ ^ (p - 2) ≤ 1 := Real.rpow_le_one ht₁_pos.le ht₁_le1 (by linarith)
      have h1 : a / t₁ ^ 2 ≥ 2 * M := by
        rw [ge_iff_le, le_div_iff₀ (sq_pos_of_pos ht₁_pos)]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp ht₁_sq
        linarith
      have h2 : -(c / 4) ≤ |c| / 4 := by
        have := neg_le_abs c; linarith
      have h3 : t₁ ^ 2 / 16 ≤ 1 / 16 := by nlinarith
      have h4 : (2 * b / (p + 2)) * t₁ ^ (p - 2) ≤ 2 * b / (p + 2) :=
        mul_le_of_le_one_right (by positivity) hpow_le
      refine ⟨t₁, ht₁_pos, ?_⟩
      dsimp only [g]
      have hdiv : -a / t₁ ^ 2 - c / 4 = -(a / t₁ ^ 2) + -(c / 4) := by ring
      rw [hdiv]
      dsimp only [M] at h1
      have hbp : 0 ≤ 2 * b / (p + 2) := by positivity
      linarith [abs_nonneg c, hbp]
    · -- a = 0 and c > 0: take small t₁ ∈ (0, 1) with t₁^2 * (1/16 + 2*b/(p+2)) < c/4
      let M : ℝ := 1 / 16 + 2 * b / (p + 2) + 1
      have hM_pos : 0 < M := by positivity
      let t₁ : ℝ := min (1 / 2) (Real.sqrt (c / (8 * M)))
      have ht₁_pos : 0 < t₁ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
      have ht₁_le1 : t₁ ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have ht₁_sq : t₁ ^ 2 ≤ c / (8 * M) := by
        have h1 : t₁ ≤ Real.sqrt (c / (8 * M)) := min_le_right _ _
        calc t₁ ^ 2 ≤ (Real.sqrt (c / (8 * M))) ^ 2 := pow_le_pow_left₀ ht₁_pos.le h1 2
          _ = c / (8 * M) := Real.sq_sqrt (by positivity)
      have hpow_le : t₁ ^ (p - 2) ≤ t₁ ^ 2 := by
        rw [← Real.rpow_natCast t₁ 2]
        exact Real.rpow_le_rpow_of_exponent_ge ht₁_pos ht₁_le1 (by norm_num; linarith)
      refine ⟨t₁, ht₁_pos, ?_⟩
      dsimp only [g]
      rw [ha0, neg_zero, zero_div, zero_sub]
      have h1 : (2 * b / (p + 2)) * t₁ ^ (p - 2) ≤ (2 * b / (p + 2)) * t₁ ^ 2 :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have h2 : M * t₁ ^ 2 ≤ c / 8 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * M)).mp ht₁_sq
        linarith
      dsimp only [M] at h2
      nlinarith
  -- Find t₂ > t₁ with g t₂ > 0
  obtain ⟨t₁, ht₁_pos, hgt₁⟩ := hneg
  let t₂ : ℝ := max (t₁ + 1) (Real.sqrt (16 * (a + |c| / 4 + 1)))
  have ht₂_gt : t₁ < t₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ht₂_pos : 0 < t₂ := lt_trans ht₁_pos ht₂_gt
  have ht₂_ge1 : 1 ≤ t₂ := by
    have h1 : Real.sqrt (16 * (a + |c| / 4 + 1)) ≤ t₂ := le_max_right _ _
    have h2 : (1 : ℝ) ≤ Real.sqrt (16 * (a + |c| / 4 + 1)) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]
      linarith [abs_nonneg c]
    exact h2.trans h1
  have hgt₂ : 0 < g t₂ := by
    dsimp only [g]
    have hsq : 16 * (a + |c| / 4 + 1) ≤ t₂ ^ 2 := by
      have h1 : Real.sqrt (16 * (a + |c| / 4 + 1)) ≤ t₂ := le_max_right _ _
      calc 16 * (a + |c| / 4 + 1) = (Real.sqrt (16 * (a + |c| / 4 + 1))) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ t₂ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have h1 : -a ≤ -a / t₂ ^ 2 := by
      have ht₂_sq_ge1 : 1 ≤ t₂ ^ 2 := by nlinarith
      have hdiv : a / t₂ ^ 2 ≤ a := div_le_self ha_nonneg ht₂_sq_ge1
      linarith [show -a / t₂ ^ 2 = -(a / t₂ ^ 2) by ring]
    have h2 : -(|c| / 4) ≤ -c / 4 := by
      have := le_abs_self c; linarith
    have h3 : 0 ≤ (2 * b / (p + 2)) * t₂ ^ (p - 2) := by positivity
    linarith
  constructor
  · -- Existence and uniqueness of positive root
    have hcont_icc : ContinuousOn g (Icc t₁ t₂) :=
      hg_cont.mono fun t ht => lt_of_lt_of_le ht₁_pos ht.1
    have hmem : (0 : ℝ) ∈ Icc (g t₁) (g t₂) := ⟨hgt₁.le, hgt₂.le⟩
    obtain ⟨k, hk_icc, hgk⟩ := intermediate_value_Icc ht₂_gt.le hcont_icc hmem
    have hk_pos : 0 < k := lt_of_lt_of_le ht₁_pos hk_icc.1
    refine ⟨k, ⟨hk_pos, by rw [hg_eq k hk_pos, hgk, mul_zero]⟩, ?_⟩
    rintro k' ⟨hk'_pos, hk'_zero⟩
    have hgk' : g k' = 0 := by
      rw [hg_eq k' hk'_pos] at hk'_zero
      exact (mul_eq_zero.mp hk'_zero).resolve_left (pow_ne_zero 2 hk'_pos.ne')
    exact hg_strictMono.injOn hk'_pos hk_pos (hgk'.trans hgk.symm)
  · -- At any positive root, reaction > 0
    intro k hk hturn
    have hid : reaction a b c p k =
        2 * k * turning a b c p k + a * k + k ^ 5 / 16 +
          b * ((p - 2) / (p + 2)) * k ^ (p + 1) := by
      dsimp only [reaction, turning]
      have hpow : k * k ^ p = k ^ (p + 1) := by
        rw [Real.rpow_add hk, Real.rpow_one, mul_comm]
      calc -a * k - c / 2 * k ^ 3 + 3 / 16 * k ^ 5 + b * k ^ (p + 1)
          = 2 * k * (-a - c / 4 * k ^ 2 + k ^ 4 / 16) +
              a * k + k ^ 5 / 16 + (4 * b / (p + 2)) * k ^ (p + 1) +
              b * ((p - 2) / (p + 2)) * k ^ (p + 1) := by
              field_simp [hp2.ne']
              ring
        _ = 2 * k * (-a - c / 4 * k ^ 2 + k ^ 4 / 16 + 2 * b / (p + 2) * k ^ p) +
              a * k + k ^ 5 / 16 + b * ((p - 2) / (p + 2)) * k ^ (p + 1) := by
              rw [← hpow]; ring
    rw [hid, hturn, mul_zero, zero_add]
    have h1 : 0 ≤ a * k := mul_nonneg ha_nonneg hk.le
    have h2 : 0 < k ^ 5 / 16 := by positivity
    have h3 : 0 ≤ b * ((p - 2) / (p + 2)) * k ^ (p + 1) := by
      have : 0 ≤ (p - 2) / (p + 2) := div_nonneg (by linarith) hp2.le
      positivity
    linarith

end OMA.P_arxiv_2606_28850

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28850.main :=
  OMA.P_arxiv_2606_28850.solution
