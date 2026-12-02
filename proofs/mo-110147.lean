import OMAStatements.S_mo_110147

open Filter Topology Finset Real

theorem OMA.solution : type_of% @OMA.S_mo_110147.main := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n => by
    have : (0 : ℝ) < 4 * ((n : ℝ) + 1) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    positivity]
  have hS (N : ℕ) :
      ∑ n ∈ range N, (1 : ℝ) / ((4 * ((n : ℝ) + 1) - 1) * (4 * ((n : ℝ) + 1)) * (4 * ((n : ℝ) + 1) + 1)) =
        ((harmonic (4 * N + 1) : ℝ) - (harmonic (2 * N) : ℝ) / 2 - (harmonic N : ℝ) / 2 - 1) / 2 := by
    induction N with
    | zero => simp [harmonic]
    | succ N ih =>
      rw [sum_range_succ, ih, show 4 * (N + 1) + 1 = 4 * N + 1 + 1 + 1 + 1 + 1 by ring,
        show 2 * (N + 1) = 2 * N + 1 + 1 by ring,
        harmonic_succ (4 * N + 1 + 1 + 1 + 1), harmonic_succ (4 * N + 1 + 1 + 1),
        harmonic_succ (4 * N + 1 + 1), harmonic_succ (4 * N + 1),
        harmonic_succ (2 * N + 1), harmonic_succ (2 * N), harmonic_succ N]
      have : 4 * ((N : ℝ) + 1) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) N]
      push_cast; field_simp; ring
  simp_rw [hS]
  have hγ := tendsto_harmonic_sub_log
  have hA := hγ.comp (tendsto_atTop_mono (fun n : ℕ => show n ≤ 4 * n + 1 by omega) tendsto_id)
  have hB := hγ.comp (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2 * n by omega) tendsto_id)
  have hL : Tendsto (fun N : ℕ => log (((4 * N + 1 : ℕ) : ℝ) / N)) atTop (𝓝 (log 4)) := by
    refine (continuousAt_log (by norm_num)).tendsto.comp ?_
    have h2 : Tendsto (fun N : ℕ => (4 : ℝ) + 1 / (N : ℝ)) atTop (𝓝 (4 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    push_cast; field_simp
  have hlim := ((((hA.sub (hB.div_const 2)).sub (hγ.div_const 2)).add
    (hL.sub (tendsto_const_nhds (x := log 2 / 2)))).sub (tendsto_const_nhds (x := (1 : ℝ)))).div_const 2
  have hval : ((eulerMascheroniConstant - eulerMascheroniConstant / 2 - eulerMascheroniConstant / 2 +
      (log 4 - log 2 / 2)) - 1) / 2 = 3 / 4 * log 2 - 1 / 2 := by
    have : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
    rw [this]; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have h1 : log (((4 * N + 1 : ℕ) : ℝ) / N) = log ((4 * N + 1 : ℕ) : ℝ) - log N := log_div (by positivity) hN'
  have h2 : log ((2 * N : ℕ) : ℝ) = log 2 + log N := by push_cast; exact log_mul (by norm_num) hN'
  dsimp only [Function.comp_def]; rw [h1, h2]; ring
