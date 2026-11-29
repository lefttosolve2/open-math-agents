import OMAReductions.R_Erdos326_erdos_326_R1

-- Credit: @Oceanswave
/-! Single-deletion minimality and Cauchy-completeness bridge (`Erdos326.erdos_326.R1.H1`). -/

open Filter
open scoped Topology Pointwise

theorem OMA.solution : OMA.R_Erdos326_erdos_326_R1.H1 := by
  rintro ⟨a, hstep, ⟨N₀, hbasis⟩, hmin, ⟨d, Nd, hd1, hlb⟩, hcauchy⟩
  have ha_strict : StrictMono a := strictMono_nat_of_lt_succ hstep
  refine ⟨a, ha_strict, ?_, ?_⟩
  · constructor
    · dsimp only
      rw [Set.isAsymptoticAddBasisOfOrder_two_iff, Nat.cofinite_eq_atTop, eventually_atTop]
      refine ⟨N₀, fun n hn => ?_⟩
      obtain ⟨i, j, hij⟩ := hbasis n hn
      exact Set.mem_add.mpr ⟨a i, ⟨i, rfl⟩, a j, ⟨j, rfl⟩, hij⟩
    · intro B hB hBA
      rw [Set.isAsymptoticAddBasisOfOrder_two_iff, Nat.cofinite_eq_atTop, eventually_atTop] at hB
      obtain ⟨M, hM⟩ := hB
      rintro _ ⟨m, rfl⟩
      by_contra ham
      obtain ⟨n, hnM, huniq⟩ := hmin m M
      obtain ⟨x, hxB, y, hyB, hxy⟩ := Set.mem_add.mp (hM n hnM)
      obtain ⟨i, rfl⟩ := hBA hxB
      obtain ⟨j, rfl⟩ := hBA hyB
      rcases huniq i j hxy with rfl | rfl
      · exact ham hxB
      · exact ham hyB
  · let f : ℕ → ℝ := fun n => (a n : ℝ) / (n : ℝ) ^ 2
    have hf_cauchy : CauchySeq f := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := hcauchy (k + 1) (by omega)
      refine ⟨max N 1, fun m hm n hn => ?_⟩
      have hmN : N ≤ m := (le_max_left N 1).trans hm
      have hnN : N ≤ n := (le_max_left N 1).trans hn
      have hm1 : 1 ≤ m := (le_max_right N 1).trans hm
      have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
      have hmn := hN m hmN n hnN
      have hnm := hN n hnN m hmN
      have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
      have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hmn_r : ((k + 1 : ℕ) : ℝ) * (a m : ℝ) * (n : ℝ) ^ 2 ≤
          ((k + 1 : ℕ) : ℝ) * (a n : ℝ) * (m : ℝ) ^ 2 + (m : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
        exact_mod_cast hmn
      have hnm_r : ((k + 1 : ℕ) : ℝ) * (a n : ℝ) * (m : ℝ) ^ 2 ≤
          ((k + 1 : ℕ) : ℝ) * (a m : ℝ) * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
        exact_mod_cast hnm
      rw [Real.dist_eq]
      have hdiff_le : |f m - f n| ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
        rw [abs_le]
        dsimp only [f]
        constructor
        · have h1 : -((m : ℝ) ^ 2 * (n : ℝ) ^ 2) ≤
              ((k + 1 : ℕ) : ℝ) * ((a m : ℝ) * (n : ℝ) ^ 2 - (a n : ℝ) * (m : ℝ) ^ 2) := by
            linarith
          have hden : 0 < ((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 := by positivity
          have h2 : (-((m : ℝ) ^ 2 * (n : ℝ) ^ 2)) / (((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2) ≤
              (((k + 1 : ℕ) : ℝ) * ((a m : ℝ) * (n : ℝ) ^ 2 - (a n : ℝ) * (m : ℝ) ^ 2)) /
                (((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right h1 hden.le
          have hl : (-((m : ℝ) ^ 2 * (n : ℝ) ^ 2)) / (((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2) =
              -(1 / ((k + 1 : ℕ) : ℝ)) := by field_simp
          have hr : (((k + 1 : ℕ) : ℝ) * ((a m : ℝ) * (n : ℝ) ^ 2 - (a n : ℝ) * (m : ℝ) ^ 2)) /
              (((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2) =
              (a m : ℝ) / (m : ℝ) ^ 2 - (a n : ℝ) / (n : ℝ) ^ 2 := by field_simp
          rwa [hl, hr] at h2
        · have h1 : ((k + 1 : ℕ) : ℝ) * ((a m : ℝ) * (n : ℝ) ^ 2 - (a n : ℝ) * (m : ℝ) ^ 2) ≤
              (m : ℝ) ^ 2 * (n : ℝ) ^ 2 := by linarith
          have hden : 0 < ((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 := by positivity
          have h2 : (((k + 1 : ℕ) : ℝ) * ((a m : ℝ) * (n : ℝ) ^ 2 - (a n : ℝ) * (m : ℝ) ^ 2)) /
                (((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2) ≤
              ((m : ℝ) ^ 2 * (n : ℝ) ^ 2) / (((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right h1 hden.le
          have hl : (((k + 1 : ℕ) : ℝ) * ((a m : ℝ) * (n : ℝ) ^ 2 - (a n : ℝ) * (m : ℝ) ^ 2)) /
              (((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2) =
              (a m : ℝ) / (m : ℝ) ^ 2 - (a n : ℝ) / (n : ℝ) ^ 2 := by field_simp
          have hr : ((m : ℝ) ^ 2 * (n : ℝ) ^ 2) / (((k + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2) =
              1 / ((k + 1 : ℕ) : ℝ) := by field_simp
          rwa [hl, hr] at h2
      exact lt_of_le_of_lt hdiff_le (by simpa [Nat.cast_add, Nat.cast_one] using hk)
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hf_cauchy
    have hc_ge : 1 / (d : ℝ) ≤ c := by
      refine ge_of_tendsto hc ?_
      rw [eventually_atTop]
      refine ⟨max Nd 1, fun n hn => ?_⟩
      have hnNd : Nd ≤ n := (le_max_left Nd 1).trans hn
      have hn1 : 1 ≤ n := (le_max_right Nd 1).trans hn
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hlb_r : (n : ℝ) ^ 2 ≤ (d : ℝ) * (a n : ℝ) := by exact_mod_cast hlb n hnNd
      dsimp only [f]
      rw [div_le_div_iff₀ hd_pos hn2_pos]
      linarith
    have hc_ne : c ≠ 0 := by
      have hpos : (0 : ℝ) < 1 / (d : ℝ) := div_pos zero_lt_one (by exact_mod_cast (by omega : 0 < d))
      linarith
    exact ⟨c, hc_ne, hc⟩
