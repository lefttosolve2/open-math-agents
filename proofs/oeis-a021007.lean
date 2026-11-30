import OMAStatements.S_oeis_a021007

/-!
Proof sketch. Let p_t be the t-th lower twin prime and q_t = p_t (p_t + 2).
If only finitely many twins fail the defining inequality of A021007, then for all large t
the sequence q is strictly log-concave at t (case i = 1). Twin primes above 3 are 5 mod 6, so
the gaps g_t = p_t - p_(t-1) are multiples of 6. An explicit polynomial identity shows that a
gap increase g_t < g_(t+1) together with g_t (g_t + 6) < 6 (p_t + 1) breaks log-concavity.
Hence either the gaps stay bounded from some point on (then the twin count grows linearly), or
g_t (g_t + 6) >= 6 (p_t + 1) for all large t (then p_t >= (t - T)^2 and the twin count is at most
T + 1 + sqrt n). Both contradict the Hardy-Littlewood asymptotic with Li_2, using
(n - 2) / log(n)^2 <= Li_2(n) and Li_2(n) <= (M - 2) / log(2)^2 + (n - M) / log(M)^2.
-/

namespace OMA.P_oeis_a021007

open OMA.S_oeis_a021007 Filter

abbrev TP (q : ℕ) : Prop := q.Prime ∧ (q + 2).Prime

theorem twinIndex_eq (p : ℕ) : twinIndex p = Nat.count TP p := by
  rw [Nat.count_eq_card_filter_range]
  rfl

theorem twinPairCount_eq (n : ℕ) : twinPairCount n = Nat.count TP (n + 1) := by
  rw [Nat.count_eq_card_filter_range]
  rfl

theorem ii {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => 1 / Real.log x ^ 2) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  apply ContinuousOn.div continuousOn_const
  · apply ContinuousOn.pow
    apply Real.continuousOn_log.mono
    intro x hx
    have : (2:ℝ) ≤ x := le_trans ha hx.1
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h0
    linarith
  · intro x hx
    have : (2:ℝ) ≤ x := le_trans ha hx.1
    have : 0 < Real.log x := Real.log_pos (by linarith)
    positivity

theorem li_lower {n : ℝ} (hn : 2 ≤ n) :
    (n - 2) / Real.log n ^ 2 ≤ ∫ x in (2:ℝ)..n, 1 / Real.log x ^ 2 := by
  have h := intervalIntegral.integral_mono_on hn
    (intervalIntegrable_const (c := 1 / Real.log n ^ 2)) (ii le_rfl hn) (fun x hx => by
      have hx2 : (2:ℝ) ≤ x := hx.1
      have hx1 : 0 < Real.log x := Real.log_pos (by linarith)
      have hxn : Real.log x ≤ Real.log n := Real.log_le_log (by linarith) hx.2
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ hx1.le hxn 2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  calc (n - 2) / Real.log n ^ 2 = (n - 2) * (1 / Real.log n ^ 2) := by ring
    _ ≤ _ := h

theorem li_upper {M n : ℝ} (hM : 2 ≤ M) (hMn : M ≤ n) :
    ∫ x in (2:ℝ)..n, 1 / Real.log x ^ 2 ≤
      (M - 2) * (1 / Real.log 2 ^ 2) + (n - M) * (1 / Real.log M ^ 2) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii le_rfl hM) (ii hM hMn)]
  have h1 := intervalIntegral.integral_mono_on hM (ii le_rfl hM)
    (intervalIntegrable_const (c := 1 / Real.log 2 ^ 2)) (fun x hx => by
      have hx2 : (2:ℝ) ≤ x := hx.1
      have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hxn : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ h2.le hxn 2)
  have h2 := intervalIntegral.integral_mono_on hMn (ii hM hMn)
    (intervalIntegrable_const (c := 1 / Real.log M ^ 2)) (fun x hx => by
      have hxM : M ≤ x := hx.1
      have h2 : 0 < Real.log M := Real.log_pos (by linarith)
      have hxn : Real.log M ≤ Real.log x := Real.log_le_log (by linarith) hxM
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ h2.le hxn 2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
  linarith

theorem li_nonneg (n : ℕ) : 0 ≤ liTwo n := by
  unfold liTwo
  apply intervalIntegral.integral_nonneg (le_max_left _ _)
  intro u _
  positivity

theorem li_eq {n : ℕ} (hn : (2:ℝ) ≤ n) :
    liTwo n = ∫ x in (2:ℝ)..(n:ℝ), 1 / Real.log x ^ 2 := by
  unfold liTwo
  rw [max_eq_right hn]

theorem hl_bounds (h : HardyLittlewoodTwin) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      K * liTwo n / 2 ≤ (twinPairCount n : ℝ) ∧ (twinPairCount n : ℝ) ≤ 3 * (K * liTwo n) / 2 := by
  have h2 : ((fun n : ℕ => (twinPairCount n : ℝ)) - fun n : ℕ => (2 * twinPrimeConstant) * liTwo n)
      =o[atTop] fun n : ℕ => (2 * twinPrimeConstant) * liTwo n := h
  have hb := h2.bound (by norm_num : (0:ℝ) < 1 / 2)
  have hev : ∀ᶠ n : ℕ in atTop, 0 < 2 * twinPrimeConstant * liTwo n ∧
      2 * twinPrimeConstant * liTwo n / 2 ≤ (twinPairCount n : ℝ) ∧
      (twinPairCount n : ℝ) ≤ 3 * (2 * twinPrimeConstant * liTwo n) / 2 := by
    filter_upwards [hb, eventually_ge_atTop 3] with n hn hn3
    simp only [Pi.sub_apply, Real.norm_eq_abs] at hn
    have hc : (1:ℝ) ≤ twinPairCount n := by
      have : 1 ≤ twinPairCount n := by
        unfold twinPairCount
        apply Finset.card_pos.mpr
        refine ⟨3, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, Nat.prime_three, Nat.prime_five⟩
      exact_mod_cast this
    have e1 := le_abs_self ((twinPairCount n : ℝ) - 2 * twinPrimeConstant * liTwo n)
    have e2 := neg_abs_le ((twinPairCount n : ℝ) - 2 * twinPrimeConstant * liTwo n)
    rcases le_or_gt (2 * twinPrimeConstant * liTwo n) 0 with hv | hv
    · exfalso
      rw [abs_of_nonpos hv] at hn
      linarith
    · rw [abs_of_pos hv] at hn
      refine ⟨hv, ?_, ?_⟩ <;> linarith
  obtain ⟨n, hn⟩ := hev.exists
  have hl := li_nonneg n
  have hK : 0 < 2 * twinPrimeConstant := by
    by_contra hK
    push_neg at hK
    nlinarith [mul_nonneg (neg_nonneg.mpr hK) hl, hn.1]
  exact ⟨2 * twinPrimeConstant, hK, hev.mono fun n hn => ⟨hn.2.1, hn.2.2⟩⟩

theorem hl_not_sqrt (h : HardyLittlewoodTwin) (A : ℝ) :
    ¬ ∀ n : ℕ, (twinPairCount n : ℝ) ≤ A + Real.sqrt n := by
  intro hA
  obtain ⟨K, hK, hev⟩ := hl_bounds h
  have hKa : 0 ≤ 512 / K := by positivity
  have hAa := abs_nonneg A
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 + |A| + 512 / K) ^ 8)
  obtain ⟨n, hn, hnN⟩ := (hev.and (eventually_ge_atTop N)).exists
  have hV2 : (2:ℝ) ≤ 2 + |A| + 512 / K := by linarith
  have hnV : (2 + |A| + 512 / K) ^ 8 ≤ (n : ℝ) := le_trans hN (by exact_mod_cast hnN)
  have h28 : (2:ℝ) ^ 8 ≤ (2 + |A| + 512 / K) ^ 8 := pow_le_pow_left₀ (by norm_num) hV2 8
  have hn2 : (2:ℝ) ≤ n := by linarith
  have hx0 : (0:ℝ) ≤ n := by positivity
  obtain ⟨w, hw⟩ : ∃ w, w = Real.sqrt (n:ℝ) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = Real.sqrt w := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = Real.sqrt u := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; exact Real.sqrt_nonneg _
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := by rw [hv]; exact Real.sqrt_nonneg _
  have f1 : w ^ 2 = n := by rw [hw]; exact Real.sq_sqrt hx0
  have f2 : u ^ 2 = w := by rw [hu]; exact Real.sq_sqrt hw0
  have f3 : v ^ 2 = u := by rw [hv]; exact Real.sq_sqrt hu0
  have e2 : w = v ^ 4 := by rw [← f2, ← f3]; ring
  have e3 : (n:ℝ) = v ^ 8 := by rw [← f1, e2]; ring
  have hvV : 2 + |A| + 512 / K ≤ v := by
    by_contra hlt
    push_neg at hlt
    have : v ^ 8 < (2 + |A| + 512 / K) ^ 8 := pow_lt_pow_left₀ hlt hv0 (by norm_num)
    linarith
  have hv1 : 1 ≤ v := by linarith
  have hvpos : 0 < v := by linarith
  have hlog : Real.log n ≤ 8 * v := by
    have e4 : Real.log (n:ℝ) = 8 * Real.log v := by
      rw [e3, Real.log_pow]
      push_cast
      ring
    have := Real.log_le_sub_one_of_pos hvpos
    linarith
  have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
  have hlog2 : Real.log n ^ 2 ≤ 64 * v ^ 2 := by
    have := pow_le_pow_left₀ hlogpos.le hlog 2
    linarith
  have hli : ((n:ℝ) - 2) / Real.log n ^ 2 ≤ liTwo n := by
    rw [li_eq hn2]
    exact li_lower hn2
  have hc := hA n
  rw [← hw, e2] at hc
  have h5 : K * (((n:ℝ) - 2) / Real.log n ^ 2) ≤ 2 * (A + v ^ 4) := by
    have := mul_le_mul_of_nonneg_left hli hK.le
    linarith [hn.1]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h5
  have hv4 : v ≤ v ^ 4 := le_self_pow₀ hv1 (by norm_num)
  have hAv : A ≤ v ^ 4 := by
    have := le_abs_self A
    linarith
  have hAv0 : 0 ≤ A + v ^ 4 := by
    have := neg_abs_le A
    linarith
  have h6 : 2 * (A + v ^ 4) * Real.log n ^ 2 ≤ 2 * (A + v ^ 4) * (64 * v ^ 2) :=
    mul_le_mul_of_nonneg_left hlog2 (by linarith)
  have hA4 : (A + v ^ 4) * (128 * v ^ 2) ≤ (2 * v ^ 4) * (128 * v ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h8 : (4:ℝ) ≤ v ^ 8 := by
    have : (2:ℝ) ^ 8 ≤ v ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith) 8
    linarith
  have hKn : K * (n:ℝ) = K * v ^ 8 := by rw [← e3]
  have hKv : 0 ≤ K * (v ^ 8 - 4) := mul_nonneg hK.le (by linarith)
  have hmain : K * v ^ 8 ≤ 512 * v ^ 6 := by
    linarith only [h5, h6, hA4, hKn, hKv]
  have h9 : v ^ 6 * (K * v ^ 2) ≤ v ^ 6 * 512 := by linarith only [hmain]
  have h10 : K * v ^ 2 ≤ 512 := le_of_mul_le_mul_left h9 (by positivity)
  have h11 : 512 / K * K = 512 := div_mul_cancel₀ 512 hK.ne'
  have h12 : (2 + |A| + 512 / K) * K ≤ v * K := mul_le_mul_of_nonneg_right hvV hK.le
  have h13 : v * K ≤ v ^ 2 * K :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hv1 (by norm_num)) hK.le
  have h14 : 0 ≤ |A| * K := mul_nonneg hAa hK.le
  linarith only [h10, h11, h12, h13, h14, hK]

theorem hl_not_linear (h : HardyLittlewoodTwin) (G A : ℝ) (hG : 0 < G) :
    ¬ ∀ n : ℕ, (n : ℝ) ≤ G * twinPairCount n + A := by
  intro hA
  obtain ⟨K, hK, hev⟩ := hl_bounds h
  have hKG : 0 ≤ 6 * K * G := by positivity
  have hL1 : 1 ≤ 6 * K * G + 1 := by linarith
  have hlogM : Real.log (Real.exp (6 * K * G + 1)) = 6 * K * G + 1 := Real.log_exp _
  have hM2 : 2 ≤ Real.exp (6 * K * G + 1) := by
    have := Real.add_one_le_exp (6 * K * G + 1)
    linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC1 : 0 ≤ (Real.exp (6 * K * G + 1) - 2) * (1 / Real.log 2 ^ 2) := by
    have : 0 ≤ Real.exp (6 * K * G + 1) - 2 := by linarith
    positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * (3 * K * G / 2 *
    ((Real.exp (6 * K * G + 1) - 2) * (1 / Real.log 2 ^ 2)) + |A|) + Real.exp (6 * K * G + 1) + 1)
  obtain ⟨n, hn, hnN⟩ := (hev.and (eventually_ge_atTop N)).exists
  have hnR : 4 * (3 * K * G / 2 * ((Real.exp (6 * K * G + 1) - 2) * (1 / Real.log 2 ^ 2)) + |A|)
      + Real.exp (6 * K * G + 1) + 1 ≤ (n : ℝ) := le_trans hN (by exact_mod_cast hnN)
  have hAa := abs_nonneg A
  have hAle := le_abs_self A
  have hKGC : 0 ≤ 3 * K * G / 2 * ((Real.exp (6 * K * G + 1) - 2) * (1 / Real.log 2 ^ 2)) := by
    positivity
  have hnM : Real.exp (6 * K * G + 1) ≤ (n : ℝ) := by linarith
  have hli := li_upper hM2 hnM
  rw [hlogM] at hli
  have hli' : liTwo n ≤ (Real.exp (6 * K * G + 1) - 2) * (1 / Real.log 2 ^ 2) +
      ((n:ℝ) - Real.exp (6 * K * G + 1)) * (1 / (6 * K * G + 1) ^ 2) := by
    rw [li_eq (by linarith)]
    exact hli
  generalize hX : ((n:ℝ) - Real.exp (6 * K * G + 1)) * (1 / (6 * K * G + 1) ^ 2) = X at hli'
  generalize hC : (Real.exp (6 * K * G + 1) - 2) * (1 / Real.log 2 ^ 2) = C at hli' hKGC hnR
  have hX0 : 0 ≤ X := by
    rw [← hX]
    have : 0 ≤ (n:ℝ) - Real.exp (6 * K * G + 1) := by linarith
    positivity
  have hXL2 : X * (6 * K * G + 1) ^ 2 = (n:ℝ) - Real.exp (6 * K * G + 1) := by
    rw [← hX]
    field_simp
  have hXL : X * (6 * K * G + 1) ≤ n := by
    have : X * (6 * K * G + 1) ≤ X * (6 * K * G + 1) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hX0
      nlinarith
    have : 0 ≤ Real.exp (6 * K * G + 1) := (Real.exp_pos _).le
    linarith
  have hc := hn.2
  have h1 : G * (twinPairCount n : ℝ) ≤ G * (3 * (K * liTwo n) / 2) :=
    mul_le_mul_of_nonneg_left hc hG.le
  have h2 : G * (3 * (K * liTwo n) / 2) ≤ G * (3 * (K * (C + X)) / 2) := by
    apply mul_le_mul_of_nonneg_left _ hG.le
    have := mul_le_mul_of_nonneg_left hli' hK.le
    linarith
  have h3 : 3 * K * G / 2 * X ≤ (6 * K * G + 1) / 4 * X := by
    apply mul_le_mul_of_nonneg_right _ hX0
    linarith
  have h4 := hA n
  nlinarith

theorem twin_mod6 {q : ℕ} (h1 : q.Prime) (h2 : (q + 2).Prime) (h4 : 4 ≤ q) : q % 6 = 5 := by
  have a2 : ¬ 2 ∣ q := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h1).mp hd
    omega
  have a3 : ¬ 3 ∣ q := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h1).mp hd
    omega
  have a3' : ¬ 3 ∣ q + 2 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp hd
    omega
  have h6 : q % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases hq : q % 6
  · exact absurd (Nat.dvd_of_mod_eq_zero (by omega)) a2
  · exact absurd (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod]; omega)) a3'
  · exact absurd (Nat.dvd_of_mod_eq_zero (by omega)) a2
  · exact absurd (Nat.dvd_of_mod_eq_zero (by omega)) a3
  · exact absurd (Nat.dvd_of_mod_eq_zero (by omega)) a2
  · rfl

theorem core (s g : ℤ) (hs : 14 ≤ s) (hD : g * (g + 6) < 6 * s) :
    (s ^ 2 - 1) ^ 2 ≤ ((s - g) ^ 2 - 1) * ((s + g + 6) ^ 2 - 1) := by
  have iden : ((s - g) ^ 2 - 1) * ((s + g + 6) ^ 2 - 1) - (s ^ 2 - 1) ^ 2
      = 2 * (6 * s - g * (g + 6)) * s ^ 2 + (6 * s - g * (g + 6)) ^ 2 - 12 * s
        - 2 * (g * (g + 6)) - 36 := by ring
  have h1 : 1 ≤ 6 * s - g * (g + 6) := by linarith
  have h2 : s ^ 2 ≤ (6 * s - g * (g + 6)) * s ^ 2 := by nlinarith [sq_nonneg s]
  have h3 : 14 * s ≤ s ^ 2 := by nlinarith
  nlinarith [sq_nonneg (6 * s - g * (g + 6))]

theorem alg (a p b g h : ℕ) (ha : a + g = p) (hb : p + h = b) (hh : g + 6 ≤ h)
    (hg : g * (g + 6) < 6 * (p + 1)) (hp : 13 ≤ p) :
    (p * (p + 2)) ^ 2 ≤ a * (a + 2) * (b * (b + 2)) := by
  have hb' : p + g + 6 ≤ b := by omega
  have step : (p + g + 6) * (p + g + 8) ≤ b * (b + 2) := Nat.mul_le_mul hb' (by omega)
  have main : (p * (p + 2)) ^ 2 ≤ a * (a + 2) * ((p + g + 6) * (p + g + 8)) := by
    have hgz : (g:ℤ) * ((g:ℤ) + 6) < 6 * ((p:ℤ) + 1) := by exact_mod_cast hg
    have hpz : (13:ℤ) ≤ p := by exact_mod_cast hp
    have hc := core ((p:ℤ) + 1) (g:ℤ) (by linarith) (by linarith)
    have ha' : (a:ℤ) = (p:ℤ) - g := by omega
    zify
    rw [ha']
    have e1 : ((p:ℤ) * ((p:ℤ) + 2)) ^ 2 = (((p:ℤ) + 1) ^ 2 - 1) ^ 2 := by ring
    have e2 : ((p:ℤ) - g) * ((p:ℤ) - g + 2) * (((p:ℤ) + g + 6) * ((p:ℤ) + g + 8)) =
        ((((p:ℤ) + 1) - g) ^ 2 - 1) * ((((p:ℤ) + 1) + g + 6) ^ 2 - 1) := by ring
    rw [e1, e2]
    exact hc
  exact le_trans main (Nat.mul_le_mul_left _ step)

theorem tp_infinite (hHL : HardyLittlewoodTwin) : (Set.ofPred TP).Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  apply hl_not_sqrt hHL (hfin.toFinset.card : ℝ)
  intro n
  have : twinPairCount n ≤ hfin.toFinset.card := by
    unfold twinPairCount
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Set.Finite.mem_toFinset]
    exact hx.2
  have h1 : (twinPairCount n : ℝ) ≤ hfin.toFinset.card := by exact_mod_cast this
  have h2 := Real.sqrt_nonneg (n:ℝ)
  linarith

end OMA.P_oeis_a021007

open OMA.S_oeis_a021007 OMA.P_oeis_a021007 in
theorem OMA.solution : type_of% @OMA.S_oeis_a021007.main := by
  intro hHL
  have hinf := tp_infinite hHL
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have hmem : ∀ t, TP (Nat.nth TP t) := Nat.nth_mem_of_infinite hinf
  have hmono : StrictMono (Nat.nth TP) := Nat.nth_strictMono hinf
  have hcount : ∀ t, Nat.count TP (Nat.nth TP t) = t := Nat.count_nth_of_infinite hinf
  have hid : ∀ t, t ≤ Nat.nth TP t := fun t => hmono.id_le t
  have hlt : ∀ t, Nat.nth TP t < Nat.nth TP (t + 1) := fun t => hmono (Nat.lt_succ_self t)
  have hconc : ∀ t, B + 1 ≤ t →
      Nat.nth TP (t - 1) * (Nat.nth TP (t - 1) + 2) * (Nat.nth TP (t + 1) * (Nat.nth TP (t + 1) + 2))
        < (Nat.nth TP t * (Nat.nth TP t + 2)) ^ 2 := by
    intro t ht
    have hA : IsA021007 (Nat.nth TP t + 2) := by
      by_contra hn
      have hmemS : Nat.nth TP t ∈ {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ ¬ IsA021007 (p + 2)} :=
        ⟨(hmem t).1, (hmem t).2, hn⟩
      have h1 := hB hmemS
      have h2 := hid t
      omega
    obtain ⟨p', hp1, hp2, hpe, hall⟩ := hA
    have hp' : p' = Nat.nth TP t := by omega
    subst hp'
    have hti : twinIndex (Nat.nth TP t) = t := by rw [twinIndex_eq]; exact hcount t
    obtain ⟨pL, pR, hL1, hL2, hLi, hR1, hR2, hRi, hineq⟩ := hall 1 one_pos (by rw [hti]; omega)
    rw [hti, twinIndex_eq] at hLi
    rw [hti, twinIndex_eq] at hRi
    have hpL : pL = Nat.nth TP (t - 1) := by
      have := Nat.nth_count (p := TP) ⟨hL1, hL2⟩
      rw [hLi] at this
      exact this.symm
    have hpR : pR = Nat.nth TP (t + 1) := by
      have := Nat.nth_count (p := TP) ⟨hR1, hR2⟩
      rw [hRi] at this
      exact this.symm
    subst hpL hpR
    exact hineq
  obtain ⟨T, hT⟩ : ∃ T, T = B + 40 := ⟨_, rfl⟩
  have hpT : ∀ t, T ≤ t → 40 ≤ Nat.nth TP t := fun t ht => le_trans (by omega) (hid t)
  have hmod : ∀ t, 4 ≤ t → Nat.nth TP t % 6 = 5 := fun t ht =>
    twin_mod6 (hmem t).1 (hmem t).2 (le_trans ht (hid t))
  have key : ∀ t, T ≤ t →
      Nat.nth TP (t + 1) - Nat.nth TP t ≤ Nat.nth TP t - Nat.nth TP (t - 1) ∨
      6 * (Nat.nth TP t + 1) ≤
        (Nat.nth TP t - Nat.nth TP (t - 1)) * (Nat.nth TP t - Nat.nth TP (t - 1) + 6) := by
    intro t ht
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    have m1 := hmod (t - 1) (by omega)
    have m2 := hmod t (by omega)
    have m3 := hmod (t + 1) (by omega)
    have l1 := hlt (t - 1)
    have l2 := hlt t
    rw [show t - 1 + 1 = t by omega] at l1
    have h6 : (Nat.nth TP t - Nat.nth TP (t - 1)) + 6 ≤ Nat.nth TP (t + 1) - Nat.nth TP t := by
      omega
    have hal := alg (Nat.nth TP (t - 1)) (Nat.nth TP t) (Nat.nth TP (t + 1))
      (Nat.nth TP t - Nat.nth TP (t - 1)) (Nat.nth TP (t + 1) - Nat.nth TP t)
      (by omega) (by omega) h6 h2 (by have := hpT t ht; omega)
    exact absurd (hconc t (by omega)) (not_lt.mpr hal)
  by_cases hcase : ∃ t₀, T ≤ t₀ ∧
      (Nat.nth TP t₀ - Nat.nth TP (t₀ - 1)) * (Nat.nth TP t₀ - Nat.nth TP (t₀ - 1) + 6)
        < 6 * (Nat.nth TP t₀ + 1)
  · obtain ⟨t₀, ht₀, hsmall⟩ := hcase
    obtain ⟨G, hG⟩ : ∃ G, G = Nat.nth TP t₀ - Nat.nth TP (t₀ - 1) := ⟨_, rfl⟩
    rw [← hG] at hsmall
    have hgap : ∀ k, Nat.nth TP (t₀ + k) - Nat.nth TP (t₀ + k - 1) ≤ G := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.add_zero]
        omega
      | succ k ih =>
        have hk := key (t₀ + k) (by omega)
        have hmo : Nat.nth TP t₀ ≤ Nat.nth TP (t₀ + k) := hmono.monotone (by omega)
        rw [show t₀ + (k + 1) = t₀ + k + 1 by omega, show t₀ + k + 1 - 1 = t₀ + k by omega]
        rcases hk with hk | hk
        · omega
        · exfalso
          have hm : (Nat.nth TP (t₀ + k) - Nat.nth TP (t₀ + k - 1)) *
              (Nat.nth TP (t₀ + k) - Nat.nth TP (t₀ + k - 1) + 6) ≤ G * (G + 6) :=
            Nat.mul_le_mul ih (by omega)
          omega
    have hG1 : 1 ≤ G := by
      have := hlt (t₀ - 1)
      rw [show t₀ - 1 + 1 = t₀ by omega] at this
      omega
    have hpos : ∀ k, Nat.nth TP (t₀ + k) ≤ Nat.nth TP t₀ + G * k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := hgap (k + 1)
        rw [show t₀ + (k + 1) - 1 = t₀ + k by omega] at h1
        have h2 := hlt (t₀ + k)
        rw [show t₀ + (k + 1) = t₀ + k + 1 by omega] at h1 ⊢
        have h3 : Nat.nth TP (t₀ + k + 1) ≤ Nat.nth TP (t₀ + k) + G := by omega
        rw [Nat.mul_succ]
        omega
    have hlin : ∀ n : ℕ, (n : ℝ) ≤ (G : ℝ) * twinPairCount n + (Nat.nth TP t₀ : ℕ) := by
      intro n
      have hcN : n ≤ G * twinPairCount n + Nat.nth TP t₀ := by
        by_cases hn : n < Nat.nth TP t₀
        · omega
        · push_neg at hn
          obtain ⟨k, hk⟩ : ∃ k, k = (n - Nat.nth TP t₀) / G := ⟨_, rfl⟩
          have h1 : Nat.nth TP (t₀ + k) ≤ n := by
            have := hpos k
            have : G * k ≤ n - Nat.nth TP t₀ := by rw [hk]; exact Nat.mul_div_le (n - Nat.nth TP t₀) G
            omega
          have h2 : t₀ + k + 1 ≤ twinPairCount n := by
            rw [twinPairCount_eq]
            have := Nat.count_monotone TP (show Nat.nth TP (t₀ + k) + 1 ≤ n + 1 by omega)
            rw [Nat.count_nth_succ_of_infinite hinf] at this
            exact this
          have h3 : n - Nat.nth TP t₀ < G * (k + 1) := by
            rw [hk]
            exact Nat.lt_mul_div_succ (n - Nat.nth TP t₀) hG1
          have h4 : G * (k + 1) ≤ G * twinPairCount n := Nat.mul_le_mul_left G (by omega)
          omega
      exact_mod_cast hcN
    exact hl_not_linear hHL G (Nat.nth TP t₀ : ℕ) (by exact_mod_cast hG1) hlin
  · push_neg at hcase
    have hsq : ∀ k, k ^ 2 ≤ Nat.nth TP (T + k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := hcase (T + k + 1) (by omega)
        rw [show T + k + 1 - 1 = T + k by omega] at h1
        have l := hlt (T + k)
        rw [show T + (k + 1) = T + k + 1 by omega]
        obtain ⟨g, hg⟩ : ∃ g, Nat.nth TP (T + k + 1) = Nat.nth TP (T + k) + g :=
          ⟨Nat.nth TP (T + k + 1) - Nat.nth TP (T + k), by omega⟩
        rw [hg, Nat.add_sub_cancel_left] at h1
        rw [hg]
        have hg2 : 2 * k + 1 ≤ g := by
          by_contra hc
          push_neg at hc
          have hc' : g ≤ 2 * k := by omega
          have := Nat.mul_le_mul hc' hc'
          nlinarith
        nlinarith
    have hcb : ∀ n : ℕ, (twinPairCount n : ℝ) ≤ ((T + 1 : ℕ) : ℝ) + Real.sqrt n := by
      intro n
      have hN : twinPairCount n ≤ T + 1 + Nat.sqrt n := by
        by_contra hc
        push_neg at hc
        have h1 : Nat.nth TP (twinPairCount n - 1) < n + 1 :=
          Nat.nth_lt_of_lt_count (by rw [← twinPairCount_eq]; omega)
        have h2 := hsq (twinPairCount n - 1 - T)
        rw [show T + (twinPairCount n - 1 - T) = twinPairCount n - 1 by omega] at h2
        have h3 : twinPairCount n - 1 - T ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by omega)
        omega
      have h1 : (twinPairCount n : ℝ) ≤ ((T + 1 + Nat.sqrt n : ℕ) : ℝ) := by exact_mod_cast hN
      have h2 := Real.nat_sqrt_le_real_sqrt (a := n)
      push_cast at h1 ⊢
      linarith
    exact hl_not_sqrt hHL _ hcb
