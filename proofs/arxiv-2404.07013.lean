import OMAStatements.S_arxiv_2404_07013

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_07013.main := by
  intro H T t s hH ht hs
  have ht0 : 0 ≤ t := ht.1
  have hs0 : 0 ≤ s := hs.1
  have hp : 0 < 2 * H := by linarith
  constructor
  · intro hHle
    have hp1 : 2 * H ≤ 1 := by linarith
    suffices h : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ^ (2 * H) - a ^ (2 * H) ≤ (b - a) ^ (2 * H) by
      rcases le_total s t with hst | hts
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hs0 hst (le_of_lt hp))),
            abs_of_nonneg (sub_nonneg.mpr hst)]
        exact h s t hs0 hst
      · rw [abs_sub_comm (t ^ (2 * H)), abs_sub_comm t s,
            abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ht0 hts (le_of_lt hp))),
            abs_of_nonneg (sub_nonneg.mpr hts)]
        exact h t s ht0 hts
    intro a b ha hab
    rcases eq_or_lt_of_le (le_trans ha hab) with hb0 | hbpos
    · have ha0 : a = 0 := by linarith
      rw [← hb0, ha0, sub_self, sub_self, Real.zero_rpow (ne_of_gt hp)]
    · have h1 : (a / b) ^ (2 * H) ≥ a / b := by
        have hu0 : 0 ≤ a / b := div_nonneg ha (le_of_lt hbpos)
        have hu1 : a / b ≤ 1 := (div_le_one hbpos).mpr hab
        calc a / b = (a / b) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (a / b) ^ (2 * H) := Real.rpow_le_rpow_of_exponent_ge' hu0 hu1 (le_of_lt hp) hp1
      have h2 : ((b - a) / b) ^ (2 * H) ≥ (b - a) / b := by
        have hv0 : 0 ≤ (b - a) / b := div_nonneg (sub_nonneg.mpr hab) (le_of_lt hbpos)
        have hv1 : (b - a) / b ≤ 1 := (div_le_one hbpos).mpr (by linarith)
        calc (b - a) / b = ((b - a) / b) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((b - a) / b) ^ (2 * H) := Real.rpow_le_rpow_of_exponent_ge' hv0 hv1 (le_of_lt hp) hp1
      have hsum : 1 ≤ (a / b) ^ (2 * H) + ((b - a) / b) ^ (2 * H) := by
        have hadd : a / b + (b - a) / b = 1 := by field_simp [ne_of_gt hbpos]; ring
        linarith
      rw [Real.div_rpow ha (le_of_lt hbpos), Real.div_rpow (sub_nonneg.mpr hab) (le_of_lt hbpos)] at hsum
      have hbp : 0 < b ^ (2 * H) := Real.rpow_pos_of_pos hbpos _
      have hmul := mul_le_mul_of_nonneg_right hsum (le_of_lt hbp)
      field_simp [ne_of_gt hbp] at hmul
      linarith
  · intro hHgt
    have hp1 : 1 < 2 * H := by linarith
    suffices h : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
        b ^ (2 * H) - a ^ (2 * H) ≤ 2 * H * T ^ (2 * H - 1) * (b - a) by
      rcases le_total s t with hst | hts
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hs0 hst (le_of_lt hp))),
            abs_of_nonneg (sub_nonneg.mpr hst)]
        exact h s t hs0 hst ht.2
      · rw [abs_sub_comm (t ^ (2 * H)), abs_sub_comm t s,
            abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ht0 hts (le_of_lt hp))),
            abs_of_nonneg (sub_nonneg.mpr hts)]
        exact h t s ht0 hts hs.2
    intro a b ha hab hbT
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun x : ℝ => x ^ (2 * H)) (Set.Icc a b) :=
        (Real.continuous_rpow_const (le_of_lt hp)).continuousOn
      have hderiv : ∀ x ∈ Set.Ioo a b,
          HasDerivAt (fun x : ℝ => x ^ (2 * H)) (2 * H * x ^ (2 * H - 1)) x := by
        intro x hx
        have hxpos : x ≠ 0 := ne_of_gt (lt_of_le_of_lt ha hx.1)
        simpa [mul_one] using Real.hasDerivAt_rpow_const (Or.inl hxpos) (p := 2 * H)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (2 * H))
        (fun x => 2 * H * x ^ (2 * H - 1)) hlt hcont hderiv
      have hc0 : 0 ≤ c := le_trans ha (le_of_lt hc.1)
      have hcT : c ≤ T := le_trans (le_of_lt hc.2) hbT
      have hpow_le : c ^ (2 * H - 1) ≤ T ^ (2 * H - 1) :=
        Real.rpow_le_rpow hc0 hcT (by linarith)
      have hsub_pos : 0 < b - a := sub_pos.mpr hlt
      have heq : b ^ (2 * H) - a ^ (2 * H) = 2 * H * c ^ (2 * H - 1) * (b - a) := by
        have := (div_eq_iff (ne_of_gt hsub_pos)).mp hslope.symm
        linarith
      rw [heq]
      have hcoeff : 2 * H * c ^ (2 * H - 1) ≤ 2 * H * T ^ (2 * H - 1) :=
        mul_le_mul_of_nonneg_left hpow_le (le_of_lt hp)
      exact mul_le_mul_of_nonneg_right hcoeff (le_of_lt hsub_pos)
