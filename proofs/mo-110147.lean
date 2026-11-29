import OMAStatements.S_mo_110147

namespace OMA.S_mo_110147

noncomputable def H (n : ℕ) : ℝ := (harmonic n : ℝ)

lemma H_succ (n : ℕ) : H (n + 1) = H n + 1 / ((n : ℝ) + 1) := by
  unfold H; rw [harmonic_succ]; push_cast; ring

lemma partialSum (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / ((4 * ((n : ℝ) + 1) - 1) * (4 * ((n : ℝ) + 1)) * (4 * ((n : ℝ) + 1) + 1))
      = 1 / 2 * H (4 * N + 1) - 1 / 4 * H (2 * N) - 1 / 4 * H N - 1 / 2 := by
  induction N with
  | zero => simp [H]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have s1 : H (4 * (N + 1) + 1) = H (4 * N + 1) + (1 / (4 * (N:ℝ) + 2) + 1 / (4 * (N:ℝ) + 3)
        + 1 / (4 * (N:ℝ) + 4) + 1 / (4 * (N:ℝ) + 5)) := by
      have e1 : 4 * (N + 1) + 1 = (4 * N + 1) + 1 + 1 + 1 + 1 := by ring
      rw [e1, H_succ (4 * N + 1 + 1 + 1 + 1), H_succ (4 * N + 1 + 1 + 1), H_succ (4 * N + 1 + 1), H_succ (4 * N + 1)]
      push_cast
      ring
    have s2 : H (2 * (N + 1)) = H (2 * N) + (1 / (2 * (N:ℝ) + 1) + 1 / (2 * (N:ℝ) + 2)) := by
      have e2 : 2 * (N + 1) = (2 * N) + 1 + 1 := by ring
      rw [e2, H_succ (2 * N + 1), H_succ (2 * N)]
      push_cast
      ring
    have s3 := H_succ N
    have t : (1 : ℝ) / ((4 * ((N : ℝ) + 1) - 1) * (4 * ((N : ℝ) + 1)) * (4 * ((N : ℝ) + 1) + 1))
        = 1 / ((4 * (N:ℝ) + 3) * (4 * (N:ℝ) + 4) * (4 * (N:ℝ) + 5)) := by
      congr 1; ring
    rw [t, s1, s2, s3]
    generalize H (4 * N + 1) = x
    generalize H (2 * N) = y
    generalize H N = z
    push_cast
    have h1 : (4 * (N:ℝ) + 2) ≠ 0 := by positivity
    have h2 : (4 * (N:ℝ) + 3) ≠ 0 := by positivity
    have h3 : (4 * (N:ℝ) + 4) ≠ 0 := by positivity
    have h4 : (4 * (N:ℝ) + 5) ≠ 0 := by positivity
    have h5 : (2 * (N:ℝ) + 1) ≠ 0 := by positivity
    have h6 : (2 * (N:ℝ) + 2) ≠ 0 := by positivity
    have h7 : ((N:ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

theorem proof : type_of% @OMA.S_mo_110147.main := by
  have hnn : ∀ n : ℕ, 0 ≤ 1 / ((4 * ((n : ℝ) + 1) - 1) * (4 * ((n : ℝ) + 1)) * (4 * ((n : ℝ) + 1) + 1)) := by
    intro n
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    apply div_nonneg zero_le_one
    apply mul_nonneg (mul_nonneg _ _) _ <;> linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  simp_rw [partialSum]
  have hg := Real.tendsto_harmonic_sub_log
  have t1 : Filter.Tendsto (fun N : ℕ => H (4 * N + 1) - Real.log ((4 * N + 1 : ℕ) : ℝ)) Filter.atTop
      (nhds Real.eulerMascheroniConstant) := by
    refine hg.comp ?_
    exact Filter.tendsto_atTop_mono (fun N => by simp only [id]; omega) Filter.tendsto_id
  have t2 : Filter.Tendsto (fun N : ℕ => H (2 * N) - Real.log ((2 * N : ℕ) : ℝ)) Filter.atTop
      (nhds Real.eulerMascheroniConstant) := by
    refine hg.comp ?_
    exact Filter.tendsto_atTop_mono (fun N => by simp only [id]; omega) Filter.tendsto_id
  have t3 : Filter.Tendsto (fun N : ℕ => H N - Real.log (N : ℝ)) Filter.atTop
      (nhds Real.eulerMascheroniConstant) := hg
  have t4 : Filter.Tendsto (fun N : ℕ => Real.log (1 + 1 / (4 * (N : ℝ)))) Filter.atTop (nhds 0) := by
    have : Filter.Tendsto (fun N : ℕ => 1 + 1 / (4 * (N : ℝ))) Filter.atTop (nhds (1 + 0)) := by
      refine tendsto_const_nhds.add ?_
      have h := tendsto_natCast_atTop_atTop (R := ℝ)
      have h4 := Filter.Tendsto.const_mul_atTop (show (0:ℝ) < 4 by norm_num) h
      exact tendsto_const_nhds.div_atTop h4
    have h := (Real.continuousAt_log (by norm_num : (1:ℝ) + 0 ≠ 0)).tendsto.comp this
    rw [add_zero, Real.log_one] at h
    exact h
  have key := ((t1.const_mul (1/2 : ℝ)).sub (t2.const_mul (1/4 : ℝ))).sub (t3.const_mul (1/4 : ℝ))
  have key2 := (key.add (t4.const_mul (1/2 : ℝ))).add_const (3 / 4 * Real.log 2 - 1 / 2)
  have hlim : (1 / 2 * Real.eulerMascheroniConstant - 1 / 4 * Real.eulerMascheroniConstant
      - 1 / 4 * Real.eulerMascheroniConstant + 1 / 2 * 0 + (3 / 4 * Real.log 2 - 1 / 2))
      = 3 / 4 * Real.log 2 - 1 / 2 := by ring
  rw [hlim] at key2
  refine key2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hlog : Real.log (1 + 1 / (4 * (N : ℝ))) = Real.log (4 * N + 1) - Real.log (4 * N) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  have h4 : Real.log (4 * (N:ℝ)) = 2 * Real.log 2 + Real.log N := by
    rw [Real.log_mul (by norm_num) hN'.ne']
    have : (4:ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; push_cast; ring
  have h2 : Real.log (2 * (N:ℝ)) = Real.log 2 + Real.log N := Real.log_mul (by norm_num) hN'.ne'
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at *
  rw [hlog, h4, h2]
  ring

end OMA.S_mo_110147

theorem OMA.solution : type_of% @OMA.S_mo_110147.main :=
  OMA.S_mo_110147.proof
