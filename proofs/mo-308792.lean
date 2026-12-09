import OMAStatements.S_mo_308792

open OMA.S_mo_308792

open Filter Topology

lemma tend_aux (A B C D : ℝ) (hC : C ≠ 0) :
    Tendsto (fun N : ℕ => (A * N + B) / (C * N + D)) atTop (𝓝 (A / C)) := by
  have h1 : Tendsto (fun N : ℕ => (A + B / (N : ℝ)) / (C + D / (N : ℝ))) atTop
      (𝓝 ((A + 0) / (C + 0))) := by
    apply Tendsto.div
    · exact tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat B)
    · exact tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat D)
    · simpa using hC
  simp only [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have e1 : A + B / (N : ℝ) = (A * N + B) / N := by field_simp
  have e2 : C + D / (N : ℝ) = (C * N + D) / N := by field_simp
  rw [e1, e2]
  exact div_div_div_cancel_right₀ hN' _ _

lemma det_aux (h1 p h3 q r s k3 k4 N : ℤ) (hh : h1 * q - p * h3 = 1) (hk : r * k4 - s * k3 = 1) :
    ((h1 + N * p) * r + p * k3) * ((h3 + N * q) * s + q * k4) -
      ((h1 + N * p) * s + p * k4) * ((h3 + N * q) * r + q * k3) = 1 := by
  have : ((h1 + N * p) * r + p * k3) * ((h3 + N * q) * s + q * k4) -
      ((h1 + N * p) * s + p * k4) * ((h3 + N * q) * r + q * k3) =
      (h1 * q - p * h3) * (r * k4 - s * k3) := by ring
  rw [this, hh, hk]; norm_num

lemma fixed_aux (a b c d : ℤ) (hdet : a * d - b * c = 1) (hc : 0 < c) (ht : 2 < |a + d|) :
    ∃ p q : ℝ, p ≠ q ∧ (c : ℝ) * p ^ 2 + ((d : ℝ) - a) * p - b = 0 ∧
      (c : ℝ) * q ^ 2 + ((d : ℝ) - a) * q - b = 0 ∧
      (p + q) / 2 = ((a : ℝ) - d) / (2 * c) ∧
      ((p - q) / 2) ^ 2 = (((a : ℝ) + d) ^ 2 - 4) / (4 * (c : ℝ) ^ 2) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h4 : (4 : ℤ) < (a + d) ^ 2 := by
    have : (2 : ℤ) ^ 2 < |a + d| ^ 2 := by
      apply pow_lt_pow_left₀ ht (by norm_num) (by norm_num)
    rw [sq_abs] at this
    simpa using this
  have h4' : (4 : ℝ) < ((a : ℝ) + d) ^ 2 := by exact_mod_cast h4
  have hdet' : (a : ℝ) * d - b * c = 1 := by exact_mod_cast hdet
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((a : ℝ) - d) / (2 * c) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.sqrt (((a : ℝ) + d) ^ 2 - 4) / (2 * c) := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by
    rw [hρ]
    apply div_pos
    · exact Real.sqrt_pos.mpr (by linarith)
    · positivity
  have hρ2 : ρ ^ 2 = (((a : ℝ) + d) ^ 2 - 4) / (4 * (c : ℝ) ^ 2) := by
    rw [hρ, div_pow, Real.sq_sqrt (by linarith)]
    ring
  have hcm : 2 * (c : ℝ) * m = (a : ℝ) - d := by
    rw [hm]; field_simp
  have key : (c : ℝ) * m ^ 2 + ((d : ℝ) - a) * m + c * ρ ^ 2 - b = 0 := by
    rw [hρ2, hm]
    field_simp
    linear_combination 16 * hdet'
  refine ⟨m + ρ, m - ρ, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; linarith
  · linear_combination key + ρ * hcm
  · linear_combination key - ρ * hcm
  · rw [hm]; ring
  · have : ((m + ρ - (m - ρ)) / 2) = ρ := by ring
    rw [this, hρ2]

lemma sqrt_aux (u y0 : ℝ) (hy : 0 < y0) (hu : 0 ≤ u) :
    |Real.sqrt u - y0| ≤ |u - y0 ^ 2| / y0 := by
  rw [le_div_iff₀ hy]
  have hs := Real.sq_sqrt hu
  have hs0 := Real.sqrt_nonneg u
  have e : |u - y0 ^ 2| = |Real.sqrt u - y0| * (Real.sqrt u + y0) := by
    have : u - y0 ^ 2 = (Real.sqrt u - y0) * (Real.sqrt u + y0) := by nlinarith
    rw [this, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt u + y0)]
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_308792.main := by
  intro z0 hz ε hε
  set x0 := z0.re with hx0
  set y0 := z0.im with hy0
  set κ : ℝ := min (ε * y0) (y0 ^ 2) / 2 with hκ
  have hκpos : 0 < κ := by
    have : 0 < min (ε * y0) (y0 ^ 2) := lt_min (by positivity) (by positivity)
    rw [hκ]; linarith
  set η : ℝ := min 1 (κ / (2 * y0 + 3)) with hη
  have hηpos : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η * (2 * y0 + 3) ≤ κ := by
    have : η ≤ κ / (2 * y0 + 3) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨P', hP1, hP2⟩ := exists_rat_btwn (show x0 + y0 < x0 + y0 + η by linarith)
  obtain ⟨Q', hQ1, hQ2⟩ := exists_rat_btwn (show y0 - x0 < y0 - x0 + η by linarith)
  obtain ⟨p, hp⟩ : ∃ p : ℤ, p = P'.num := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = (P'.den : ℤ) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = Q'.num := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = (Q'.den : ℤ) := ⟨_, rfl⟩
  have hqpos : 0 < q := by rw [hq]; exact_mod_cast P'.den_pos
  have hrpos : 0 < r := by rw [hr]; exact_mod_cast Q'.den_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hPc : (P' : ℝ) = (p : ℝ) / q := by
    rw [hp, hq]; push_cast; exact Rat.cast_def P'
  have hQc : (Q' : ℝ) = (s : ℝ) / r := by
    rw [hs, hr]; push_cast; exact Rat.cast_def Q'
  have hcop1 : IsCoprime p q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := P'.reduced
    simpa [hp, hq, Int.gcd] using this
  have hcop2 : IsCoprime s r := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := Q'.reduced
    simpa [hs, hr, Int.gcd] using this
  obtain ⟨u1, v1, huv1⟩ := hcop1
  obtain ⟨u2, v2, huv2⟩ := hcop2
  -- h = [[v1, p], [-u1, q]], k = [[r, s], [-u2, v2]]
  have hh : v1 * q - p * (-u1) = 1 := by linarith
  have hk : r * v2 - s * (-u2) = 1 := by linarith
  have hβ1pos : (0 : ℝ) < (q : ℝ) * r := by positivity
  have hsum : 0 < (P' : ℝ) + Q' := by
    have h5 : η * (2 * y0 + 3) ≤ y0 ^ 2 / 2 := by
      refine hη2.trans ?_
      rw [hκ]
      have := min_le_right (ε * y0) (y0 ^ 2)
      linarith
    have : η < y0 := by nlinarith
    linarith
  have hτ1pos : (0 : ℝ) < (p : ℝ) * r + q * s := by
    have h1 := hsum
    rw [hPc, hQc] at h1
    have : (p : ℝ) * r + q * s = ((p : ℝ) / q + s / r) * (q * r) := by field_simp
    rw [this]
    positivity
  obtain ⟨a0, ha0⟩ : ∃ a0 : ℝ, a0 = (v1 : ℝ) * r + p * (-(u2 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨d0, hd0⟩ : ∃ d0 : ℝ, d0 = (-(u1 : ℝ)) * s + q * (v2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (-(u1 : ℝ)) * r + q * (-(u2 : ℝ)) := ⟨_, rfl⟩
  have hne : (q : ℝ) * r ≠ 0 := hβ1pos.ne'
  have hT1 := tend_aux (((p : ℝ) * r + q * s) / 2) ((a0 + d0) / 2) ((q : ℝ) * r) c0 hne
  have hT2 := tend_aux (((p : ℝ) * r - q * s) / 2) ((a0 - d0) / 2) ((q : ℝ) * r) c0 hne
  have hT3 := tend_aux 0 1 ((q : ℝ) * r) c0 hne
  have e1 : (((p : ℝ) * r + q * s) / 2) / ((q : ℝ) * r) = ((P' : ℝ) + Q') / 2 := by
    rw [hPc, hQc]; field_simp
  have e2 : (((p : ℝ) * r - q * s) / 2) / ((q : ℝ) * r) = ((P' : ℝ) - Q') / 2 := by
    rw [hPc, hQc]; field_simp
  rw [e1] at hT1
  rw [e2] at hT2
  simp only [zero_div] at hT3
  set F : ℕ → ℝ := fun N =>
    ((((p : ℝ) * r + q * s) * N + (a0 + d0)) / (2 * (((q : ℝ) * r) * N + c0))) ^ 2 -
      (1 / (((q : ℝ) * r) * N + c0)) ^ 2 -
      (x0 - (((p : ℝ) * r - q * s) * N + (a0 - d0)) / (2 * (((q : ℝ) * r) * N + c0))) ^ 2 with hF
  have hlim : Tendsto F atTop (𝓝 ((((P' : ℝ) + Q') / 2) ^ 2 - 0 ^ 2 -
      (x0 - ((P' : ℝ) - Q') / 2) ^ 2)) := by
    have h1 : Tendsto (fun N : ℕ => ((((p : ℝ) * r + q * s) * N + (a0 + d0)) /
        (2 * (((q : ℝ) * r) * N + c0)))) atTop (𝓝 (((P' : ℝ) + Q') / 2)) :=
      hT1.congr (fun N => by
        rw [show (((p : ℝ) * r + q * s) / 2 * N + (a0 + d0) / 2) =
          (((p : ℝ) * r + q * s) * N + (a0 + d0)) / 2 by ring, div_div])
    have h2 : Tendsto (fun N : ℕ => ((((p : ℝ) * r - q * s) * N + (a0 - d0)) /
        (2 * (((q : ℝ) * r) * N + c0)))) atTop (𝓝 (((P' : ℝ) - Q') / 2)) :=
      hT2.congr (fun N => by
        rw [show (((p : ℝ) * r - q * s) / 2 * N + (a0 - d0) / 2) =
          (((p : ℝ) * r - q * s) * N + (a0 - d0)) / 2 by ring, div_div])
    have h3 : Tendsto (fun N : ℕ => (1 / (((q : ℝ) * r) * N + c0))) atTop (𝓝 0) :=
      hT3.congr (fun N => by rw [zero_mul, zero_add])
    exact ((h1.pow 2).sub (h3.pow 2)).sub ((tendsto_const_nhds.sub h2).pow 2)
  have hcpos : Tendsto (fun N : ℕ => ((q : ℝ) * r) * N + c0) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop hβ1pos tendsto_natCast_atTop_atTop)
  have htpos : Tendsto (fun N : ℕ => ((p : ℝ) * r + q * s) * N + (a0 + d0)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop hτ1pos tendsto_natCast_atTop_atTop)
  -- the limit is close to y0 ^ 2
  have hLim : |(((P' : ℝ) + Q') / 2) ^ 2 - 0 ^ 2 - (x0 - ((P' : ℝ) - Q') / 2) ^ 2 - y0 ^ 2| < κ := by
    have hη3 : η * (2 * y0 + 3) ≤ κ := hη2
    have f1 : 0 < ((P' : ℝ) + Q') / 2 - y0 := by linarith
    have f2 : ((P' : ℝ) + Q') / 2 - y0 < η := by linarith
    have f3 : -η < ((P' : ℝ) - Q') / 2 - x0 := by linarith
    have f4 : ((P' : ℝ) - Q') / 2 - x0 < η := by linarith
    have hfac : (((P' : ℝ) + Q') / 2) ^ 2 - y0 ^ 2 =
        (((P' : ℝ) + Q') / 2 - y0) * ((((P' : ℝ) + Q') / 2 - y0) + 2 * y0) := by ring
    have g2 : 0 < (((P' : ℝ) + Q') / 2) ^ 2 - y0 ^ 2 := by
      rw [hfac]; exact mul_pos f1 (by linarith)
    have g1 : (((P' : ℝ) + Q') / 2) ^ 2 - y0 ^ 2 < κ - η := by
      rw [hfac]
      have h6 : (((P' : ℝ) + Q') / 2 - y0) * ((((P' : ℝ) + Q') / 2 - y0) + 2 * y0) <
          η * (η + 2 * y0) :=
        mul_lt_mul'' f2 (by linarith) f1.le (by linarith)
      nlinarith
    have g3 : (x0 - ((P' : ℝ) - Q') / 2) ^ 2 < η := by
      have h7 : (x0 - ((P' : ℝ) - Q') / 2) ^ 2 = (((P' : ℝ) - Q') / 2 - x0) ^ 2 := by ring
      rw [h7]
      have h8 : |((P' : ℝ) - Q') / 2 - x0| < η := abs_lt.2 ⟨f3, f4⟩
      have h9 : (((P' : ℝ) - Q') / 2 - x0) ^ 2 = |((P' : ℝ) - Q') / 2 - x0| ^ 2 := (sq_abs _).symm
      rw [h9]
      nlinarith [abs_nonneg (((P' : ℝ) - Q') / 2 - x0)]
    have g4 : 0 ≤ (x0 - ((P' : ℝ) - Q') / 2) ^ 2 := sq_nonneg _
    have hηκ : η < κ := by nlinarith
    have h00 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h00, abs_lt]
    constructor <;> linarith
  obtain ⟨N, hN1, hN2, hN3⟩ := ((hcpos.eventually_gt_atTop 0).and
    ((htpos.eventually_gt_atTop 2).and
      (Metric.tendsto_nhds.1 hlim κ hκpos))).exists
  -- the matrix
  have hdet := det_aux v1 p (-u1) q r s (-u2) v2 (N : ℤ) hh hk
  obtain ⟨cN, hcN⟩ : ∃ cN : ℤ, cN = (-u1 + (N : ℤ) * q) * r + q * (-u2) := ⟨_, rfl⟩
  obtain ⟨aN, haN⟩ : ∃ aN : ℤ, aN = (v1 + (N : ℤ) * p) * r + p * (-u2) := ⟨_, rfl⟩
  obtain ⟨bN, hbN⟩ : ∃ bN : ℤ, bN = (v1 + (N : ℤ) * p) * s + p * v2 := ⟨_, rfl⟩
  obtain ⟨dN, hdN⟩ : ∃ dN : ℤ, dN = (-u1 + (N : ℤ) * q) * s + q * v2 := ⟨_, rfl⟩
  have hdet2 : aN * dN - bN * cN = 1 := by rw [haN, hbN, hcN, hdN]; exact hdet
  have hcR : (cN : ℝ) = ((q : ℝ) * r) * N + c0 := by
    rw [hcN, hc0]; push_cast; ring
  have haR : (aN : ℝ) = ((p : ℝ) * r) * N + a0 := by
    rw [haN, ha0]; push_cast; ring
  have hdR : (dN : ℝ) = ((q : ℝ) * s) * N + d0 := by
    rw [hdN, hd0]; push_cast; ring
  have hcpos' : (0 : ℝ) < cN := by rw [hcR]; exact hN1
  have hcZ : 0 < cN := by exact_mod_cast hcpos'
  have htR : (aN : ℝ) + dN = ((p : ℝ) * r + q * s) * N + (a0 + d0) := by
    rw [haR, hdR]; ring
  have htZ : 2 < |aN + dN| := by
    have : (2 : ℝ) < ((aN + dN : ℤ) : ℝ) := by push_cast; rw [htR]; exact hN2
    have h2 : (2 : ℤ) < aN + dN := by exact_mod_cast this
    exact lt_of_lt_of_le h2 (le_abs_self _)
  obtain ⟨pp, qq, hpq, hpp, hqq, hmid, hrad⟩ := fixed_aux aN bN cN dN hdet2 hcZ htZ
  have hy2 : ((pp - qq) / 2) ^ 2 - (x0 - (pp + qq) / 2) ^ 2 = F N := by
    have hcne : (cN : ℝ) ≠ 0 := hcpos'.ne'
    have h1 : (((p : ℝ) * r - q * s) * N + (a0 - d0)) = (aN : ℝ) - dN := by
      rw [haR, hdR]; ring
    rw [hF]
    simp only []
    rw [hrad, hmid, h1, ← hcR, ← htR]
    field_simp
    ring
  have hFN : |F N - y0 ^ 2| < 2 * κ := by
    have := hN3
    rw [Real.dist_eq] at this
    have h2 := hLim
    calc |F N - y0 ^ 2| = |(F N - ((((P' : ℝ) + Q') / 2) ^ 2 - 0 ^ 2 - (x0 - ((P' : ℝ) - Q') / 2) ^ 2)) +
          ((((P' : ℝ) + Q') / 2) ^ 2 - 0 ^ 2 - (x0 - ((P' : ℝ) - Q') / 2) ^ 2 - y0 ^ 2)| := by
            congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ < 2 * κ := by linarith
  have hmin1 : 2 * κ ≤ ε * y0 := by
    rw [hκ]; have := min_le_left (ε * y0) (y0 ^ 2); linarith
  have hmin2 : 2 * κ ≤ y0 ^ 2 := by
    rw [hκ]; have := min_le_right (ε * y0) (y0 ^ 2); linarith
  have hypos : 0 < F N := by
    have := (abs_lt.1 hFN).1
    linarith
  refine ⟨aN, bN, cN, dN, hdet2, htZ, pp, qq, hpq, hpp, hqq, ⟨x0, Real.sqrt (F N)⟩, ?_, ?_, ?_⟩
  · exact Real.sqrt_pos.mpr hypos
  · rw [Complex.dist_eq_re_im]
    have hs := sqrt_aux (F N) y0 hz hypos.le
    have h3 : |F N - y0 ^ 2| / y0 < ε := by
      rw [div_lt_iff₀ hz]; linarith
    have : Real.sqrt ((x0 - z0.re) ^ 2 + (Real.sqrt (F N) - z0.im) ^ 2) = |Real.sqrt (F N) - y0| := by
      rw [hx0, hy0, sub_self]
      simp [Real.sqrt_sq_eq_abs]
    simp only []
    rw [this]
    exact lt_of_le_of_lt hs h3
  · show (x0 - (pp + qq) / 2) ^ 2 + (Real.sqrt (F N)) ^ 2 = ((pp - qq) / 2) ^ 2
    rw [Real.sq_sqrt hypos.le, ← hy2]
    ring
