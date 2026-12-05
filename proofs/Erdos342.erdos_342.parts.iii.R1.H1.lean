import OMAReductions.R_Erdos342_erdos_342_parts_iii_R1

-- Step Erdos342.erdos_342.parts.iii.R1.H1: hypothesis H1 of reduction Erdos342.erdos_342.parts.iii.R1
-- Credit: @xor2k

open Filter
open scoped Classical Topology

theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_iii_R1.H1 := by
  intro a hmono hgrowth
  unfold Set.upperDensity
  suffices ht : Tendsto (fun b : ℕ => (Set.range a).partialDensity Set.univ b) atTop (𝓝 0) by
    exact ht.limsup_eq
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m0, hm0⟩ := exists_nat_one_div_lt (half_pos hε)
  set M := m0 + 1 with hM_def
  have hM_pos : 0 < M := by omega
  have h1M_lt : (1 : ℝ) / (M : ℝ) < ε / 2 := by
    simpa [hM_def, Nat.cast_add, Nat.cast_one] using hm0
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hgrowth M)
  obtain ⟨B0, hB0⟩ := exists_nat_gt (((N0 + 1 : ℕ) : ℝ) / (ε / 2))
  refine ⟨max B0 1, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := (le_max_right _ _).trans hb
  have hbB0 : B0 ≤ b := (le_max_left _ _).trans hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hpd_nonneg : 0 ≤ (Set.range a).partialDensity Set.univ b := by
    unfold Set.partialDensity
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hpd_nonneg]
  have hden : (Set.univ ∩ Set.Iio b).ncard = b := by
    rw [Set.univ_inter]
    have hcoe : (Set.Iio b : Set ℕ) = ((Finset.range b : Finset ℕ) : Set ℕ) := by
      ext x
      simp [Finset.mem_range]
    rw [hcoe, Set.ncard_coe_finset, Finset.card_range]
  have hsub : (Set.range a ∩ Set.univ) ∩ Set.Iio b ⊆
      (((Finset.range (N0 + b / M + 1)).image a : Finset ℕ) : Set ℕ) := by
    intro x hx
    rw [Set.inter_univ] at hx
    obtain ⟨⟨n, rfl⟩, hlt⟩ := hx
    rw [Set.mem_Iio] at hlt
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨n, Finset.mem_range.mpr ?_, rfl⟩
    by_cases hn : n < N0
    · exact Nat.lt_of_lt_of_le hn (Nat.le_trans (Nat.le_add_right N0 (b / M)) (Nat.le_succ _))
    · have hMn : M * n ≤ a n := hN0 n (by omega)
      have hMlt : M * n < b := lt_of_le_of_lt hMn hlt
      have hndiv : n ≤ b / M := (Nat.le_div_iff_mul_le hM_pos).mpr (by rw [mul_comm]; omega)
      exact Nat.lt_succ_of_le (le_trans hndiv (Nat.le_add_left (b / M) N0))
  have hnum : ((Set.range a ∩ Set.univ) ∩ Set.Iio b).ncard ≤ N0 + b / M + 1 := by
    calc ((Set.range a ∩ Set.univ) ∩ Set.Iio b).ncard
        ≤ (((Finset.range (N0 + b / M + 1)).image a : Finset ℕ) : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((Finset.range (N0 + b / M + 1)).image a).card := Set.ncard_coe_finset _
      _ ≤ (Finset.range (N0 + b / M + 1)).card := Finset.card_image_le
      _ = N0 + b / M + 1 := Finset.card_range _
  have hdiv_le : ((b / M : ℕ) : ℝ) / (b : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by
    have hmul : (b / M) * M ≤ b := Nat.div_mul_le_self b M
    have hmulR : ((b / M : ℕ) : ℝ) * (M : ℝ) ≤ (b : ℝ) := by exact_mod_cast hmul
    have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    rw [div_le_div_iff₀ hb_pos hMposR]
    linarith
  have hN0_lt : ((N0 + 1 : ℕ) : ℝ) / (b : ℝ) < ε / 2 := by
    have hlt1 : ((N0 + 1 : ℕ) : ℝ) / (ε / 2) < (b : ℝ) :=
      lt_of_lt_of_le hB0 (by exact_mod_cast hbB0)
    exact (div_lt_iff₀ hb_pos).mpr (by
      have := (div_lt_iff₀ (half_pos hε)).mp hlt1
      linarith)
  unfold Set.partialDensity
  rw [hden]
  have hnumR : (((Set.range a ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) ≤
      ((N0 + 1 : ℕ) : ℝ) + ((b / M : ℕ) : ℝ) := by
    have : ((Set.range a ∩ Set.univ) ∩ Set.Iio b).ncard ≤ (N0 + 1) + b / M := by omega
    exact_mod_cast this
  calc (((Set.range a ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) / (b : ℝ)
      ≤ (((N0 + 1 : ℕ) : ℝ) + ((b / M : ℕ) : ℝ)) / (b : ℝ) :=
        div_le_div_of_nonneg_right hnumR (le_of_lt hb_pos)
    _ = ((N0 + 1 : ℕ) : ℝ) / (b : ℝ) + ((b / M : ℕ) : ℝ) / (b : ℝ) := add_div _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hN0_lt (lt_of_le_of_lt hdiv_le h1M_lt)
    _ = ε := add_halves ε
