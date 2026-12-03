import OMAStatements.S_mo_336959

namespace OMA.P_mo_336959

open OMA.S_mo_336959
open Filter
open scoped Topology

private lemma norm_phase (n : ℕ) : ‖phase n‖ = 1 := by
  unfold phase
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_exp_I_sub_exp_I_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have h1 : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h1, norm_mul, mul_comm Complex.I (b : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
      (Complex.exp (Complex.I * (t : ℂ)) * Complex.I) t := by
    intro t
    have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have hmul : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
      simpa using hid.const_mul Complex.I
    exact hmul.cexp
  have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
    (f' := fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)) * Complex.I)
    (s := Set.univ) (x := b) (y := a) (C := 1)
    (fun t _ => (hderiv t).hasDerivWithinAt)
    (fun t _ => by
      rw [norm_mul, Complex.norm_I, mul_one, mul_comm Complex.I (t : ℂ),
        Complex.norm_exp_ofReal_mul_I])
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  rw [h1, norm_mul, mul_comm Complex.I (b : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul] at hbound
  simpa [one_mul, Real.norm_eq_abs] using hbound

theorem solution :
    (¬ ∃ z : ℂ, Tendsto partialSum atTop (𝓝 z)) ∧
    Tendsto (fun n : ℕ => partialSum n / (n : ℂ) - phase n) atTop (𝓝 0) := by
  constructor
  · rintro ⟨z, hz⟩
    have hshift : Tendsto (fun n : ℕ => partialSum (n + 1)) atTop (𝓝 z) :=
      hz.comp (tendsto_add_atTop_nat 1)
    have hdiff : Tendsto (fun n : ℕ => partialSum (n + 1) - partialSum n) atTop (𝓝 (z - z)) :=
      hshift.sub hz
    rw [sub_self] at hdiff
    have hphase_tend : Tendsto (fun n : ℕ => phase (n + 1)) atTop (𝓝 0) := by
      refine hdiff.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      unfold partialSum
      have hsub : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : n + 1 ∉ Finset.Icc 2 n := by simp
      rw [hsub, Finset.sum_insert hnot, add_sub_cancel_right]
    have hnorm := hphase_tend.norm
    simp only [norm_phase, norm_zero] at hnorm
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm
    norm_num at h10
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let c : ℝ := min (ε / 12) (1 / 2)
    have hc_pos : 0 < c := lt_min (by linarith) (by norm_num)
    have hc_le_half : c ≤ 1 / 2 := min_le_right _ _
    have hc_le_eps : c ≤ ε / 12 := min_le_left _ _
    have hlog_tend : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hratio_tend : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (Real.log (n : ℝ) + Real.log c))
        atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ => Real.log c / Real.log (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog_tend
      have hden : Tendsto (fun n : ℕ => 1 + Real.log c / Real.log (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hinv
      rw [add_zero] at hden
      have hrecip : Tendsto (fun n : ℕ => (1 + Real.log c / Real.log (n : ℝ))⁻¹) atTop (𝓝 1⁻¹) :=
        hden.inv₀ one_ne_zero
      rw [inv_one] at hrecip
      refine hrecip.congr' ?_
      filter_upwards [hlog_tend.eventually_gt_atTop 0] with n hn
      field_simp [hn.ne']
    have hlog_ratio : Tendsto (fun n : ℕ => Real.pi * Real.log (Real.log (n : ℝ) / (Real.log (n : ℝ) + Real.log c)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ) / (Real.log (n : ℝ) + Real.log c)))
          atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_tend
      rw [Real.log_one] at h1
      simpa using h1.const_mul Real.pi
    have hev1 : ∀ᶠ n : ℕ in atTop,
        Real.pi * Real.log (Real.log (n : ℝ) / (Real.log (n : ℝ) + Real.log c)) < ε / 4 :=
      hlog_ratio.eventually (gt_mem_nhds (by linarith))
    have hev2 : ∀ᶠ n : ℕ in atTop, 4 / ε < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (4 / ε)
    have hev3 : ∀ᶠ n : ℕ in atTop, 2 / c < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 / c)
    have hev4 : ∀ᶠ n : ℕ in atTop, 1 - Real.log c < Real.log (n : ℝ) :=
      hlog_tend.eventually_gt_atTop (1 - Real.log c)
    have hev := (eventually_ge_atTop 4).and (hev1.and (hev2.and (hev3.and hev4)))
    rw [eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hn4, hpi_lt, hn_eps, hn_c, hlog_big⟩ := hN n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [dist_zero_right]
    have hrew : partialSum n / (n : ℂ) - phase n =
        ((∑ k ∈ Finset.Icc 2 n, (phase k - phase n)) - phase n) / (n : ℂ) := by
      unfold partialSum
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
      have hcard : n + 1 - 2 = n - 1 := by omega
      rw [hcard, nsmul_eq_mul]
      have hcast : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hcast]
      field_simp [hn_ne]
      ring
    rw [hrew, norm_div, Complex.norm_natCast]
    let m : ℕ := Nat.floor (c * (n : ℝ))
    have hm_ge2 : 2 ≤ m := by
      have h2 : (2 : ℝ) ≤ c * (n : ℝ) := by
        have := (div_lt_iff₀ hc_pos).mp hn_c
        linarith
      exact Nat.le_floor h2
    have hm_le_n : m ≤ n := by
      have h1 : c * (n : ℝ) ≤ (n : ℝ) := by nlinarith
      exact Nat.floor_le_of_le h1
    have hsplit : Finset.Icc 2 n = Finset.Icc 2 m ∪ Finset.Icc (m + 1) n := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 2 m) (Finset.Icc (m + 1) n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    have hsum_split : (∑ k ∈ Finset.Icc 2 n, (phase k - phase n)) =
        (∑ k ∈ Finset.Icc 2 m, (phase k - phase n)) + ∑ k ∈ Finset.Icc (m + 1) n, (phase k - phase n) := by
      rw [hsplit, Finset.sum_union hdisj]
    have hpart1 : ‖∑ k ∈ Finset.Icc 2 m, (phase k - phase n)‖ ≤ 2 * (c * (n : ℝ)) := by
      calc ‖∑ k ∈ Finset.Icc 2 m, (phase k - phase n)‖
          ≤ ∑ k ∈ Finset.Icc 2 m, ‖phase k - phase n‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Icc 2 m, (2 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            calc ‖phase k - phase n‖
                ≤ ‖phase k‖ + ‖phase n‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_phase, norm_phase]; norm_num
        _ = ((Finset.Icc 2 m).card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ (m : ℝ) * 2 := by
            have hcard : (Finset.Icc 2 m).card ≤ m := by rw [Nat.card_Icc]; omega
            have hcast : ((Finset.Icc 2 m).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard
            linarith
        _ ≤ (c * (n : ℝ)) * 2 := by
            have hfl : (m : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
            linarith
        _ = 2 * (c * (n : ℝ)) := by ring
    have hpart2 : ‖∑ k ∈ Finset.Icc (m + 1) n, (phase k - phase n)‖ ≤ (n : ℝ) * (ε / 4) := by
      have hterm : ∀ k ∈ Finset.Icc (m + 1) n, ‖phase k - phase n‖ ≤ ε / 4 := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hk_gt : c * (n : ℝ) < (k : ℝ) := by
          have h1 : c * (n : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk.1
          linarith
        have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
        have hcn_pos : 0 < c * (n : ℝ) := mul_pos hc_pos hn_pos
        have hk_pos : 0 < (k : ℝ) := lt_trans hcn_pos hk_gt
        have hlog_cn : Real.log (c * (n : ℝ)) = Real.log (n : ℝ) + Real.log c := by
          rw [Real.log_mul hc_pos.ne' hn_pos.ne', add_comm]
        have hlog_cn_pos : 0 < Real.log (n : ℝ) + Real.log c := by linarith
        have hlog_k_ge : Real.log (n : ℝ) + Real.log c ≤ Real.log (k : ℝ) := by
          rw [← hlog_cn]
          exact Real.log_le_log hcn_pos hk_gt.le
        have hlog_k_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le hlog_cn_pos hlog_k_ge
        have hlog_k_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos hk_le
        have hlog_n_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog_k_pos hlog_k_le
        have hdiff_le : |Real.pi * Real.log (Real.log k) - Real.pi * Real.log (Real.log n)| ≤
            Real.pi * Real.log (Real.log (n : ℝ) / (Real.log (n : ℝ) + Real.log c)) := by
          have hll_le : Real.log (Real.log k) ≤ Real.log (Real.log n) :=
            Real.log_le_log hlog_k_pos hlog_k_le
          rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonpos (sub_nonpos.mpr hll_le), neg_sub]
          rw [← Real.log_div hlog_n_pos.ne' hlog_k_pos.ne']
          refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
          exact Real.log_le_log (div_pos hlog_n_pos hlog_k_pos)
            (div_le_div_of_nonneg_left hlog_n_pos.le hlog_cn_pos hlog_k_ge)
        calc ‖phase k - phase n‖
            ≤ |Real.pi * Real.log (Real.log k) - Real.pi * Real.log (Real.log n)| :=
              norm_exp_I_sub_exp_I_le _ _
          _ ≤ Real.pi * Real.log (Real.log (n : ℝ) / (Real.log (n : ℝ) + Real.log c)) := hdiff_le
          _ ≤ ε / 4 := hpi_lt.le
      calc ‖∑ k ∈ Finset.Icc (m + 1) n, (phase k - phase n)‖
          ≤ ∑ k ∈ Finset.Icc (m + 1) n, ‖phase k - phase n‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Icc (m + 1) n, (ε / 4) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc (m + 1) n).card : ℝ) * (ε / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (ε / 4) := by
            have hcard : (Finset.Icc (m + 1) n).card ≤ n := by rw [Nat.card_Icc]; omega
            have hcast : ((Finset.Icc (m + 1) n).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
            exact mul_le_mul_of_nonneg_right hcast (by linarith)
    have hnum_le : ‖(∑ k ∈ Finset.Icc 2 n, (phase k - phase n)) - phase n‖ ≤
        2 * (c * (n : ℝ)) + (n : ℝ) * (ε / 4) + 1 := by
      rw [hsum_split]
      calc ‖(∑ k ∈ Finset.Icc 2 m, (phase k - phase n)) +
              (∑ k ∈ Finset.Icc (m + 1) n, (phase k - phase n)) - phase n‖
          ≤ ‖(∑ k ∈ Finset.Icc 2 m, (phase k - phase n)) +
              (∑ k ∈ Finset.Icc (m + 1) n, (phase k - phase n))‖ + ‖phase n‖ := norm_sub_le _ _
        _ ≤ (‖∑ k ∈ Finset.Icc 2 m, (phase k - phase n)‖ +
              ‖∑ k ∈ Finset.Icc (m + 1) n, (phase k - phase n)‖) + 1 := by
            rw [norm_phase]
            gcongr
            exact norm_add_le _ _
        _ ≤ 2 * (c * (n : ℝ)) + (n : ℝ) * (ε / 4) + 1 := by linarith
    rw [div_lt_iff₀ hn_pos]
    have h1_lt : (1 : ℝ) < (n : ℝ) * (ε / 4) := by
      have := (div_lt_iff₀ hε).mp hn_eps
      linarith
    have h2c : 2 * (c * (n : ℝ)) ≤ (n : ℝ) * (ε / 6) := by nlinarith
    linarith

end OMA.P_mo_336959

theorem OMA.solution : type_of% @OMA.S_mo_336959.main := OMA.P_mo_336959.solution
