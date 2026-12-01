import OMAReductions.R_Erdos1184_erdos_1184_R1_H2_R1

-- Step Erdos1184.erdos_1184.R1.H2.R1.H1.
-- Credit: @AlexZander-666
-- Original proof, released under the Apache-2.0 license.

open Filter

theorem OMA.solution : OMA.R_Erdos1184_erdos_1184_R1_H2_R1.H1 := by
  intro F G hG hF α hα m hm
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have heps : 0 < 1 / (2 * (m : ℝ)) := by positivity
  obtain ⟨δ, hδ, hGδ⟩ := Metric.continuousAt_iff.mp (hG α hα)
    (1 / (2 * (m : ℝ))) heps
  obtain ⟨d, hd⟩ := exists_nat_one_div_lt (show 0 < min δ (min (α - 1) 1) from
    lt_min hδ (lt_min (sub_pos.mpr hα) zero_lt_one))
  have hdδ : 1 / ((d + 1 : ℕ) : ℝ) < δ := by
    simpa only [Nat.cast_add, Nat.cast_one] using hd.trans_le (min_le_left δ (min (α - 1) 1))
  have hdα : 1 / ((d + 1 : ℕ) : ℝ) < α - 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      hd.trans_le ((min_le_right δ (min (α - 1) 1)).trans (min_le_left (α - 1) 1))
  have hd1 : 1 / ((d + 1 : ℕ) : ℝ) < 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      hd.trans_le ((min_le_right δ (min (α - 1) 1)).trans (min_le_right (α - 1) 1))
  obtain ⟨M, hM⟩ := exists_nat_gt (α + 1)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hF M (2 * m) (by omega))
  refine ⟨d + 1, max K 2, by omega, ?_⟩
  intro k hk n hn
  have hkK : K ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hr1 : 1 < Real.log (n : ℝ) / Real.log (k : ℝ) := by
    have := (abs_lt.mp hn).1
    linarith
  have hrM : Real.log (n : ℝ) / Real.log (k : ℝ) < (M : ℝ) := by
    have := (abs_lt.mp hn).2
    linarith
  have hn0 : n ≠ 0 := by
    intro hn0
    subst n
    norm_num at hr1
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
  have hkn : k < n := by
    have hlogs : Real.log (k : ℝ) < Real.log (n : ℝ) := by
      simpa only [one_mul] using (lt_div_iff₀ hlogk).mp hr1
    exact_mod_cast (Real.log_lt_log_iff hkpos hnpos).mp hlogs
  have hnM : n ≤ k ^ M := by
    have hlogs : Real.log (n : ℝ) < Real.log ((k : ℝ) ^ M) := by
      rw [Real.log_pow]
      exact (div_lt_iff₀ hlogk).mp hrM
    have hnM' : (n : ℝ) < (k : ℝ) ^ M :=
      (Real.log_lt_log_iff hnpos (pow_pos hkpos M)).mp hlogs
    exact_mod_cast hnM'.le
  have hfirst := hK k hkK n hkn hnM
  have hsecond : |G (Real.log (n : ℝ) / Real.log (k : ℝ)) - G α| <
      1 / (2 * (m : ℝ)) := by
    simpa only [Real.dist_eq] using hGδ (by simpa only [Real.dist_eq] using hn.trans hdδ)
  calc
    |F n k - G α| ≤
        |F n k - G (Real.log (n : ℝ) / Real.log (k : ℝ))| +
        |G (Real.log (n : ℝ) / Real.log (k : ℝ)) - G α| := abs_sub_le _ _ _
    _ ≤ 1 / ((2 * m : ℕ) : ℝ) + 1 / (2 * (m : ℝ)) := add_le_add hfirst hsecond.le
    _ = 1 / (m : ℝ) := by push_cast; field_simp [ne_of_gt hmpos]; ring
