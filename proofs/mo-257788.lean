import OMAStatements.S_mo_257788

open OMA.S_mo_257788 MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private lemma empirical_abs_le_half {k : ℕ} (hk : 0 < k) (s : Coloring (2 * k - 1) (2 * k)) :
    |empirical s (1 / 2)| ≤ 1 / 2 := by
  have hfloor : ⌊(1 / 2 : ℝ) * (2 * k : ℕ)⌋₊ = k := by
    have : (1 / 2 : ℝ) * (2 * k : ℕ) = (k : ℝ) := by push_cast; ring
    rw [this, Nat.floor_natCast]
  unfold empirical
  rw [hfloor]
  have hIcc_sub : Finset.Icc 1 k ⊆ Finset.Icc 1 (2 * k) := Finset.Icc_subset_Icc_right (by omega)
  have hcard_le : (s.val ∩ Finset.Icc 1 k).card ≤ k := by
    calc (s.val ∩ Finset.Icc 1 k).card ≤ (Finset.Icc 1 k).card := Finset.card_le_card Finset.inter_subset_right
      _ = k := by simp
  have hcard_ge : k - 1 ≤ (s.val ∩ Finset.Icc 1 k).card := by
    have hunion : (s.val ∪ Finset.Icc 1 k).card ≤ 2 * k := by
      calc (s.val ∪ Finset.Icc 1 k).card ≤ (Finset.Icc 1 (2 * k)).card :=
            Finset.card_le_card (Finset.union_subset s.2.1 hIcc_sub)
        _ = 2 * k := by simp
    have hinc := Finset.card_union_add_card_inter s.val (Finset.Icc 1 k)
    have hs_card : s.val.card = 2 * k - 1 := s.2.2
    have hIcc_card : (Finset.Icc 1 k).card = k := by simp
    omega
  let m : ℕ := 2 * k - 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 1 ≤ m := by omega
    exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hm_ge1
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := by linarith
  have hdiff : |(((s.val ∩ Finset.Icc 1 k).card : ℝ) / (m : ℝ) - 1 / 2)| = 1 / (2 * (m : ℝ)) := by
    have hcases : (s.val ∩ Finset.Icc 1 k).card = k ∨ (s.val ∩ Finset.Icc 1 k).card = k - 1 := by omega
    have hm_eq : (m : ℝ) = 2 * (k : ℝ) - 1 := by
      have : m + 1 = 2 * k := by omega
      have hcast : (m : ℝ) + 1 = 2 * (k : ℝ) := by exact_mod_cast this
      linarith
    rcases hcases with h | h
    · rw [h]
      have hval : (k : ℝ) / (m : ℝ) - 1 / 2 = 1 / (2 * (m : ℝ)) := by
        field_simp [hm_pos.ne']
        linarith
      rw [hval, abs_of_pos (by positivity)]
    · rw [h]
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast (by omega : 1 ≤ k) |> Nat.cast_sub
      rw [hk1]
      have hval : ((k : ℝ) - 1) / (m : ℝ) - 1 / 2 = -(1 / (2 * (m : ℝ))) := by
        field_simp [hm_pos.ne']
        linarith
      rw [hval, abs_neg, abs_of_pos (by positivity)]
  rw [abs_mul, abs_of_pos hsqrt_pos, hdiff]
  have hmul : Real.sqrt (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / (2 * Real.sqrt (m : ℝ)) := by
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    field_simp [hm_pos.ne', hsqrt_pos.ne']
    linarith
  rw [hmul]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_257788.main := by
  refine ⟨gaussianReal 0 (1 / 4 : NNReal) (Ioi (3 / 2 : ℝ)), ?_, ?_⟩
  · have hv : ((1 / 4 : NNReal) : ℝ) ≠ 0 := by norm_num
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 / 4 : NNReal) ≠ 0),
        withDensity_apply _ measurableSet_Ioi]
    have hpos : ∀ x : ℝ, (0 : ℝ≥0∞) < ENNReal.ofReal (gaussianPDFReal 0 (1 / 4) x) := fun x => by
      refine ENNReal.ofReal_pos.mpr ?_
      unfold gaussianPDFReal
      positivity
    have hne : ∫⁻ x in Ioi (3 / 2 : ℝ), ENNReal.ofReal (gaussianPDFReal 0 (1 / 4) x) ≠ 0 := by
      intro h0
      have hae := (lintegral_eq_zero_iff (measurable_gaussianPDFReal 0 (1 / 4)).ennreal_ofReal).mp h0
      have hvol : volume (Ioi (3 / 2 : ℝ)) ≠ 0 := by simp
      have hzero : volume (Ioi (3 / 2 : ℝ)) = 0 := by
        have hsub : Ioi (3 / 2 : ℝ) ⊆ {x | ENNReal.ofReal (gaussianPDFReal 0 (1 / 4) x) ≠ 0} :=
          fun x _ => (hpos x).ne'
        have hmeas_zero : volume.restrict (Ioi (3 / 2 : ℝ))
            {x | ENNReal.ofReal (gaussianPDFReal 0 (1 / 4) x) ≠ 0} = 0 := hae
        rw [Measure.restrict_apply' measurableSet_Ioi] at hmeas_zero
        have : {x | ENNReal.ofReal (gaussianPDFReal 0 (1 / 4) x) ≠ 0} ∩ Ioi (3 / 2 : ℝ) =
            Ioi (3 / 2 : ℝ) := Set.inter_eq_right.mpr hsub
        rw [this] at hmeas_zero
        exact hmeas_zero
      exact hvol hzero
    exact pos_iff_ne_zero.mpr hne
  · intro k hk Ω _ μ _ C _ _ B hB_meas hB_law
    have hmeas_Ioi : MeasurableSet (Ioi (3 / 2 : ℝ)) := measurableSet_Ioi
    rw [← hB_law, Measure.map_apply hB_meas hmeas_Ioi]
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_preimage, Set.mem_Ioi] at hω
    simp only [Set.mem_ofPred_eq]
    have hemp := empirical_abs_le_half hk (C ω)
    have htri : |B (1 / 2) ω| - |empirical (C ω) (1 / 2)| ≤ |empirical (C ω) (1 / 2) - B (1 / 2) ω| := by
      have := abs_sub_abs_le_abs_sub (B (1 / 2) ω) (empirical (C ω) (1 / 2))
      rwa [abs_sub_comm] at this
    have hB_abs : 3 / 2 < |B (1 / 2) ω| := lt_of_lt_of_le hω (le_abs_self _)
    linarith
