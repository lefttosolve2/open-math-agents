import OMAStatements.S_mse_511378

open OMA.S_mse_511378 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mse_511378.main := by
  let f : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 1) ^ 3
  have hsumm : Summable f := by
    have h : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) := by
      rw [Real.summable_one_div_nat_pow]
      norm_num
    have h' : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3) :=
      (summable_nat_add_iff 1).2 h
    simpa only [f, Nat.cast_add, Nat.cast_one] using h'
  have hlo : (6 : ℝ) / 5 < zetaThree := by
    have hle : ∑ n ∈ Finset.range 16, (1 : ℝ) / ((n : ℝ) + 1) ^ 3 ≤ zetaThree :=
      hsumm.sum_le_tsum (Finset.range 16) (fun n _ => by positivity)
    have hnum : (6 : ℝ) / 5 < ∑ n ∈ Finset.range 16, (1 : ℝ) / ((n : ℝ) + 1) ^ 3 := by
      norm_num [Finset.sum_range_succ]
    linarith
  have hhi : zetaThree < (11 : ℝ) / 9 := by
    have hsplit : zetaThree = (∑ n ∈ Finset.range 3, f n) + ∑' n : ℕ, f (n + 3) := by
      change ∑' n : ℕ, f n = _
      exact (hsumm.sum_add_tsum_nat_add 3).symm
    let g : ℕ → ℝ := fun n => (1 : ℝ) / 2 * (1 / ((n : ℝ) + 3) ^ 2 - 1 / ((n : ℝ) + 4) ^ 2)
    have htel_sum : HasSum g ((1 : ℝ) / 18) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ N : ℕ,
            ∑ n ∈ Finset.range N, g n =
              (1 : ℝ) / 18 - (1 : ℝ) / 2 * (1 / ((N : ℝ) + 3) ^ 2) := by
          intro N
          induction N with
          | zero => norm_num
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            dsimp only [g]
            push_cast
            ring
        simp_rw [hpart]
        have hbase : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 3)) atTop (nhds 0) := by
          have hc := hbase.comp (tendsto_add_atTop_nat 2)
          convert hc using 1
          ext N
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
          ring
        have h0sq : Tendsto (fun N : ℕ => (1 : ℝ) / 2 * (1 / ((N : ℝ) + 3) ^ 2)) atTop (nhds 0) := by
          have hm := (h0.mul h0).const_mul ((1 : ℝ) / 2)
          convert hm using 1
          · ext N; field_simp
          · norm_num
        simpa using tendsto_const_nhds.sub h0sq
      · intro n
        dsimp only [g]
        have h2 : ((n : ℝ) + 3) ^ 2 ≤ ((n : ℝ) + 4) ^ 2 := by
          gcongr; linarith
        have h3 : (1 : ℝ) / ((n : ℝ) + 4) ^ 2 ≤ 1 / ((n : ℝ) + 3) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) h2
        linarith
    have htail_le : (∑' n : ℕ, f (n + 3)) ≤ (1 : ℝ) / 18 := by
      rw [← htel_sum.tsum_eq]
      refine Summable.tsum_le_tsum ?_ ((summable_nat_add_iff 3).2 hsumm) htel_sum.summable
      intro n
      dsimp only [f, g]
      have hdiff : (1 : ℝ) / 2 * (1 / ((n : ℝ) + 3) ^ 2 - 1 / ((n : ℝ) + 4) ^ 2) -
          1 / (((n + 3 : ℕ) : ℝ) + 1) ^ 3 =
          (3 * ((n : ℝ) + 3) + 1) / (2 * ((n : ℝ) + 3) ^ 2 * ((n : ℝ) + 4) ^ 3) := by
        push_cast
        have h1 : (n : ℝ) + 3 ≠ 0 := by positivity
        have h2 : (n : ℝ) + 4 ≠ 0 := by positivity
        have h3 : (n : ℝ) + 3 + 1 ≠ 0 := by positivity
        field_simp
        ring
      have hnn : 0 ≤ (3 * ((n : ℝ) + 3) + 1) / (2 * ((n : ℝ) + 3) ^ 2 * ((n : ℝ) + 4) ^ 3) := by
        positivity
      linarith
    have hhead : ∑ n ∈ Finset.range 3, f n = (251 : ℝ) / 216 := by
      dsimp only [f]
      norm_num [Finset.sum_range_succ]
    rw [hsplit, hhead]
    linarith [htail_le]
  refine ⟨hlo, hhi, ?_⟩
  intro a b hb0 hb10 heq
  rw [heq] at hlo hhi
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb0
  have h1 : (6 : ℝ) * (b : ℝ) < 5 * (a : ℝ) := by
    have := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 5) hbpos).1 hlo
    linarith
  have h2 : (9 : ℝ) * (a : ℝ) < 11 * (b : ℝ) := by
    have := (div_lt_div_iff₀ hbpos (by norm_num : (0 : ℝ) < 9)).1 hhi
    linarith
  have h1z : (6 : ℤ) * (b : ℤ) < 5 * a := by exact_mod_cast h1
  have h2z : 9 * a < (11 : ℤ) * (b : ℤ) := by exact_mod_cast h2
  interval_cases b <;> omega
