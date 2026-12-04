import OMAStatements.S_mo_336959
import Mathlib

open Filter Topology Finset

theorem ph_norm (a : ℝ) : ‖Complex.exp (Complex.I * (a : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I a

theorem ph_diff (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have h : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [h, norm_mul, ph_norm, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
  simpa [Real.norm_eq_abs] using this

theorem ph_two (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ 2 := by
  calc _ ≤ ‖Complex.exp (Complex.I * (a : ℂ))‖ + ‖Complex.exp (Complex.I * (b : ℂ))‖ :=
        norm_sub_le _ _
    _ = 2 := by rw [ph_norm, ph_norm]; norm_num

theorem ph_pt (K n k : ℕ) (e : ℝ) (he : 0 < e) (hK : 1 ≤ K) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hL : 4 * Real.pi * Real.log K / e < Real.log ((n : ℝ) / K)) :
    ‖OMA.S_mo_336959.phase k - OMA.S_mo_336959.phase n‖ ≤ (if k * K ≤ n then 2 else 0) + e / 4 := by
  unfold OMA.S_mo_336959.phase
  split_ifs with hc
  · have := ph_two (Real.pi * Real.log (Real.log k)) (Real.pi * Real.log (Real.log n))
    linarith
  · push Not at hc
    refine (ph_diff _ _).trans ?_
    have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hlk : 0 < Real.log k := Real.log_pos hk1
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hlkn : Real.log k ≤ Real.log n := Real.log_le_log (by linarith) hkn'
    have hlln : Real.log (Real.log k) ≤ Real.log (Real.log n) := Real.log_le_log hlk hlkn
    have hlK : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK)
    rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_nonneg (by linarith)]
    -- log log n - log log k ≤ (log n - log k) / log k
    have h1 : Real.log (Real.log n) - Real.log (Real.log k) ≤ (Real.log n - Real.log k) / Real.log k := by
      rw [← Real.log_div (lt_of_lt_of_le hlk hlkn).ne' hlk.ne']
      have := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hlk hlkn) hlk)
      rw [sub_div, div_self hlk.ne']
      exact this
    -- log n - log k ≤ log K
    have hnk : (n : ℝ) < k * K := by exact_mod_cast hc
    have h2 : Real.log n - Real.log k ≤ Real.log K := by
      rw [← Real.log_div (by linarith : (0:ℝ) < n).ne' (by linarith : (0:ℝ) < k).ne']
      exact Real.log_le_log (div_pos (by linarith) (by linarith))
        (by rw [div_le_iff₀ (by linarith)]; linarith)
    have hLp : 0 < Real.log ((n : ℝ) / K) := by
      have : 0 ≤ 4 * Real.pi * Real.log K / e := by positivity
      linarith
    have hnK : 0 < (n : ℝ) / K := div_pos (by linarith) hKpos
    have h3 : Real.log ((n : ℝ) / K) ≤ Real.log k :=
      Real.log_le_log hnK (by rw [div_le_iff₀ hKpos]; linarith)
    have h4 : Real.log (Real.log n) - Real.log (Real.log k) ≤ Real.log K / Real.log ((n : ℝ) / K) :=
      h1.trans (div_le_div₀ hlK h2 hLp h3)
    have h5 : Real.pi * (Real.log K / Real.log ((n : ℝ) / K)) ≤ e / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hLp]
      rw [div_lt_iff₀ he] at hL
      linarith
    calc Real.pi * (Real.log (Real.log n) - Real.log (Real.log k))
        ≤ Real.pi * (Real.log K / Real.log ((n : ℝ) / K)) :=
          mul_le_mul_of_nonneg_left h4 Real.pi_pos.le
      _ ≤ e / 4 := h5
      _ = 0 + e / 4 := by ring

theorem ph_count (K n : ℕ) (hK : 1 ≤ K) :
    (∑ k ∈ Icc 2 n, (if k * K ≤ n then (2 : ℝ) else 0)) ≤ 2 * ((n : ℝ) / K) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsub : (Icc 2 n).filter (fun k => k * K ≤ n) ⊆ Icc 1 (n / K) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    simp only [Finset.mem_Icc]
    exact ⟨by omega, (Nat.le_div_iff_mul_le (by omega)).2 hk.2⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have : ((n / K : ℕ) : ℝ) ≤ (n : ℝ) / K := Nat.cast_div_le
  have : (((Icc 2 n).filter (fun k => k * K ≤ n)).card : ℝ) ≤ (n : ℝ) / K :=
    (Nat.cast_le.2 hc).trans this
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_336959.main := by
  constructor
  · rintro ⟨z, hz⟩
    have h1 := (hz.comp (tendsto_add_atTop_nat 1)).sub hz
    rw [sub_self] at h1
    have h2 : ∀ n ≥ 1, OMA.S_mo_336959.partialSum (n + 1) - OMA.S_mo_336959.partialSum n =
        OMA.S_mo_336959.phase (n + 1) := by
      intro n hn
      unfold OMA.S_mo_336959.partialSum
      rw [Finset.sum_Icc_succ_top (by omega)]
      ring
    rw [Metric.tendsto_atTop] at h1
    obtain ⟨N, hN⟩ := h1 1 one_pos
    have := hN (N + 1) (by omega)
    simp only [Function.comp_apply] at this
    rw [dist_zero_right, h2 _ (by omega)] at this
    unfold OMA.S_mo_336959.phase at this
    rw [ph_norm] at this
    exact lt_irrefl _ this
  · rw [Metric.tendsto_atTop]
    intro e he
    obtain ⟨M, hM⟩ := exists_nat_gt (8 / e)
    set K : ℕ := M + 2 with hKdef
    have hK1 : 1 ≤ K := by omega
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hKe : 8 / e < K := by
      have : (M : ℝ) ≤ K := by exact_mod_cast (show M ≤ K by omega)
      linarith
    have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) / K)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hKpos)
    have ev1 := hlog.eventually_gt_atTop (4 * Real.pi * Real.log K / e)
    have ev2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (4 / e)
    have ev3 := eventually_ge_atTop 2
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ev1.and (ev2.and ev3))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hL, hn4, hn2⟩ := hN n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [dist_zero_right]
    have hcard : (((Icc 2 n).card : ℕ) : ℂ) = (n : ℂ) - 1 := by
      rw [Nat.card_Icc, Nat.cast_sub (by omega)]; push_cast; ring
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hrepr : OMA.S_mo_336959.partialSum n / n - OMA.S_mo_336959.phase n =
        ((∑ k ∈ Icc 2 n, (OMA.S_mo_336959.phase k - OMA.S_mo_336959.phase n)) -
          OMA.S_mo_336959.phase n) / n := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
      unfold OMA.S_mo_336959.partialSum
      field_simp
      ring
    rw [hrepr, norm_div, Complex.norm_natCast, div_lt_iff₀ hnpos]
    have hph : ‖OMA.S_mo_336959.phase n‖ = 1 := by
      unfold OMA.S_mo_336959.phase; exact ph_norm _
    have hsum : ‖∑ k ∈ Icc 2 n, (OMA.S_mo_336959.phase k - OMA.S_mo_336959.phase n)‖ ≤
        2 * ((n : ℝ) / K) + n * (e / 4) := by
      refine (norm_sum_le _ _).trans ?_
      have hpt : ∀ k ∈ Icc 2 n, ‖OMA.S_mo_336959.phase k - OMA.S_mo_336959.phase n‖ ≤
          (if k * K ≤ n then 2 else 0) + e / 4 := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        exact ph_pt K n k e he hK1 hk.1 hk.2 hL
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hc1 := ph_count K n hK1
      have hc2 : ((Icc 2 n).card : ℝ) ≤ n := by
        rw [Nat.card_Icc]; exact_mod_cast (show n + 1 - 2 ≤ n by omega)
      have : ((Icc 2 n).card : ℝ) * (e / 4) ≤ n * (e / 4) :=
        mul_le_mul_of_nonneg_right hc2 (by positivity)
      linarith
    have hfin := (norm_sub_le _ _).trans (add_le_add_right hsum ‖OMA.S_mo_336959.phase n‖)
    rw [hph] at hfin
    have hKe' : 2 * ((n : ℝ) / K) < n * (e / 4) := by
      rw [mul_div_assoc', div_lt_iff₀ hKpos]
      rw [div_lt_iff₀ he] at hKe
      nlinarith
    have hne : (1 : ℝ) < n * (e / 4) := by
      rw [div_lt_iff₀ he] at hn4
      nlinarith
    have hq : (n : ℝ) * (e / 4) = e * n / 4 := by ring
    rw [hq] at hfin hKe' hne
    rw [norm_sub_rev] at hfin
    linarith
