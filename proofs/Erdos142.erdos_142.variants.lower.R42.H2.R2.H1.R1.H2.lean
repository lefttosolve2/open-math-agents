import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1

-- Credit: @lnv-louis

/-!
For a finite set of indices, discard the indices outside `A` and the index zero,
whose reciprocal in Lean is zero. Group what remains by the dyadic intervals
`[2^j, 2^(j+1))`. Each term in the `j`-th block is at most `1/2^j`, so by the
counting hypothesis the contribution of that block is at most `C/(j+1)^2`.
Taking the empty subset in the hypothesis gives `C ≥ 0`. The convergent series
of these nonnegative bounds uniformly bounds every finite sum; the terms of
the reciprocal series are nonnegative, so that series is summable.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1.H2 := by
  classical
  intro A C hcount
  have hC : 0 ≤ C := by simpa using hcount 0 ∅ (Finset.empty_subset _) (by simp)
  let bound (j : ℕ) : ℝ := C / ((j : ℝ) + 1) ^ 2
  have hpSeries : Summable (fun j : ℕ => 1 / (j : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hbound : Summable bound := by
    have hshift := (summable_nat_add_iff 1).mpr hpSeries
    simpa [bound, div_eq_mul_inv, Nat.cast_add] using hshift.mul_left C
  apply summable_of_sum_le (c := ∑' j, bound j)
  · exact fun n => Set.indicator_nonneg (fun x _ => by positivity) n
  · intro F
    let T := F.filter (fun n => n ∈ A ∧ n ≠ 0)
    have hindicator : ∑ n ∈ F, A.indicator (fun n : ℕ => (n : ℝ)⁻¹) n =
        ∑ n ∈ T, (n : ℝ)⁻¹ := by
      simp only [T, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : n ∈ A <;> by_cases hz : n = 0 <;> simp [hn, hz]
    rw [hindicator, ← Finset.sum_fiberwise_of_maps_to (g := Nat.log 2)
      (t := T.image (Nat.log 2)) (fun _ hn => Finset.mem_image_of_mem _ hn)]
    calc
      _ ≤ ∑ j ∈ T.image (Nat.log 2), bound j := by
        apply Finset.sum_le_sum
        intro j _
        let S := T.filter (fun n => Nat.log 2 n = j)
        have hblock : S ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) := by
          intro n hn
          obtain ⟨hnT, hlog⟩ := Finset.mem_filter.mp hn
          have hn0 := (Finset.mem_filter.mp hnT).2.2
          rw [← hlog]
          exact Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hn0,
            Nat.lt_pow_succ_log_self (by decide) n⟩
        have hcard := hcount j S hblock (fun n hn =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.1)
        calc
          ∑ n ∈ S, (n : ℝ)⁻¹ ≤ ∑ _n ∈ S, ((2 : ℝ) ^ j)⁻¹ := by
            apply Finset.sum_le_sum
            intro n hn
            apply inv_anti₀ (by positivity)
            exact_mod_cast (Finset.mem_Ico.mp (hblock hn)).1
          _ = (S.card : ℝ) / (2 : ℝ) ^ j := by simp [div_eq_mul_inv]
          _ ≤ bound j := (div_le_div_iff₀ (by positivity) (by positivity)).2 hcard
      _ ≤ ∑' j, bound j := hbound.sum_le_tsum _ (fun _ _ => by dsimp [bound]; positivity)
