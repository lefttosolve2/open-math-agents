import OMAStatements.S_arxiv_1910_02916

-- Credit: @Oceanswave

/-!
The two triples `((√(9 + 3δ) - 3) / 3, 0, 0)` and `(0, 0, δ^(1/6))` are nonnegative, attain
`gain = δ`, and have objective values `√(9 + 3δ) - 3` and `√δ` respectively. For any feasible
nonnegative triple `(c1, c2, c3)` with `v = vol c1 c2 c3`, elementary sum-of-squares identities
show `3 * gain c1 c2 c3 ≤ 6v + v²` when `v ≤ 3` (giving `√(9 + 3δ) - 3 ≤ v`) and
`gain c1 c2 c3 ≤ v²` when `3 ≤ v` (giving `√δ ≤ v`). Hence `min (√(9 + 3δ) - 3) (√δ)` is the
least element of `feasibleVols δ`, and therefore its infimum.
-/

open OMA.S_arxiv_1910_02916

private lemma gain_le_small {c1 c2 c3 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hv : vol c1 c2 c3 ≤ 3) :
    3 * gain c1 c2 c3 ≤ 6 * vol c1 c2 c3 + (vol c1 c2 c3) ^ 2 := by
  have hc2_sq : c2 ^ 2 ≤ 1 := by
    have h : 3 * c2 ^ 2 ≤ vol c1 c2 c3 := by
      rw [vol]
      have h3 : 0 ≤ c3 ^ 3 := pow_nonneg hc3 3
      linarith
    linarith
  have hc2_le : c2 ≤ 1 := by nlinarith
  have hc3_le : c3 ^ 3 ≤ 3 := by
    have h : c3 ^ 3 ≤ vol c1 c2 c3 := by
      rw [vol]
      have h2 : 0 ≤ c2 ^ 2 := sq_nonneg c2
      linarith
    linarith
  have hdiff : 6 * vol c1 c2 c3 + (vol c1 c2 c3) ^ 2 - 3 * gain c1 c2 c3 =
      6 * c2 ^ 2 * (3 - 2 * c2) + 2 * c3 ^ 3 * (3 - c3 ^ 3) +
        18 * c1 * c2 ^ 2 + 6 * c1 * c3 ^ 3 + 6 * c2 ^ 2 * c3 ^ 3 := by
    rw [vol, gain]; ring
  have h32 : 0 ≤ 3 - 2 * c2 := by linarith
  have h33 : 0 ≤ 3 - c3 ^ 3 := by linarith
  have hnonneg : 0 ≤ 6 * c2 ^ 2 * (3 - 2 * c2) + 2 * c3 ^ 3 * (3 - c3 ^ 3) +
      18 * c1 * c2 ^ 2 + 6 * c1 * c3 ^ 3 + 6 * c2 ^ 2 * c3 ^ 3 := by
    positivity
  linarith

private lemma gain_le_large {c1 c2 c3 : ℝ} (hc1 : 0 ≤ c1) (_hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hv : 3 ≤ vol c1 c2 c3) :
    gain c1 c2 c3 ≤ (vol c1 c2 c3) ^ 2 := by
  have hdiff : 3 * ((vol c1 c2 c3) ^ 2 - gain c1 c2 c3) =
      6 * c1 * (vol c1 c2 c3 - 3) + 2 * c2 ^ 2 * (vol c1 c2 c3 - 3) +
        6 * c2 ^ 2 * (c2 - 1) ^ 2 + 6 * c2 ^ 4 + 30 * c1 * c2 ^ 2 +
        12 * c1 * c3 ^ 3 + 16 * c2 ^ 2 * c3 ^ 3 := by
    rw [vol, gain]; ring
  have hsub : 0 ≤ vol c1 c2 c3 - 3 := by linarith
  have hnonneg : 0 ≤ 6 * c1 * (vol c1 c2 c3 - 3) + 2 * c2 ^ 2 * (vol c1 c2 c3 - 3) +
      6 * c2 ^ 2 * (c2 - 1) ^ 2 + 6 * c2 ^ 4 + 30 * c1 * c2 ^ 2 +
      12 * c1 * c3 ^ 3 + 16 * c2 ^ 2 * c3 ^ 3 := by
    positivity
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02916.main := by
  intro δ hδ
  have hsq : Real.sqrt (9 + 3 * δ) ^ 2 = 9 + 3 * δ := Real.sq_sqrt (by linarith)
  have h3le : 3 ≤ Real.sqrt (9 + 3 * δ) := Real.le_sqrt_of_sq_le (by linarith)
  have h1_gain : gain ((Real.sqrt (9 + 3 * δ) - 3) / 3) 0 0 = δ := by
    calc
      gain ((Real.sqrt (9 + 3 * δ) - 3) / 3) 0 0
        = (Real.sqrt (9 + 3 * δ) ^ 2 - 9) / 3 := by rw [gain]; ring
      _ = δ := by rw [hsq]; ring
  have h1_vol : vol ((Real.sqrt (9 + 3 * δ) - 3) / 3) 0 0 = Real.sqrt (9 + 3 * δ) - 3 := by
    rw [vol]; ring
  have hr6 : (δ ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    have h6 : ((1 : ℝ) / 6) * ((6 : ℕ) : ℝ) = 1 := by norm_num
    rw [h6, Real.rpow_one]
  have hr3 : (δ ^ ((1 : ℝ) / 6)) ^ (3 : ℕ) = Real.sqrt δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le, Real.sqrt_eq_rpow]
    have h3 : ((1 : ℝ) / 6) * ((3 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [h3]
  have h2_gain : gain 0 0 (δ ^ ((1 : ℝ) / 6)) = δ := by
    rw [gain, hr6]; ring
  have h2_vol : vol 0 0 (δ ^ ((1 : ℝ) / 6)) = Real.sqrt δ := by
    rw [vol, hr3]; ring
  refine ⟨?_, ⟨h1_gain.ge, h1_vol⟩, ⟨h2_gain.ge, h2_vol⟩⟩
  apply IsLeast.csInf_eq
  refine ⟨?_, ?_⟩
  · rcases min_cases (Real.sqrt (9 + 3 * δ) - 3) (Real.sqrt δ) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]
      exact ⟨(Real.sqrt (9 + 3 * δ) - 3) / 3, 0, 0, by linarith, le_rfl, le_rfl,
        h1_gain.ge, h1_vol.symm⟩
    · rw [hmin]
      exact ⟨0, 0, δ ^ ((1 : ℝ) / 6), le_rfl, le_rfl, Real.rpow_nonneg hδ.le _,
        h2_gain.ge, h2_vol.symm⟩
  · rintro v ⟨c1, c2, c3, hc1, hc2, hc3, hgain, rfl⟩
    have hv0 : 0 ≤ vol c1 c2 c3 := by rw [vol]; positivity
    rcases le_total (vol c1 c2 c3) 3 with hv | hv
    · have hle := gain_le_small hc1 hc2 hc3 hv
      have hsq' : (vol c1 c2 c3 + 3) ^ 2 = 9 + 6 * vol c1 c2 c3 + (vol c1 c2 c3) ^ 2 := by ring
      have hsqrt : Real.sqrt (9 + 3 * δ) ≤ vol c1 c2 c3 + 3 :=
        Real.sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
      exact (min_le_left _ _).trans (by linarith)
    · have hle := gain_le_large hc1 hc2 hc3 hv
      have hsqrt : Real.sqrt δ ≤ vol c1 c2 c3 :=
        Real.sqrt_le_iff.mpr ⟨hv0, hgain.trans hle⟩
      exact (min_le_right _ _).trans hsqrt
