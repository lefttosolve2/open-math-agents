import OMAReductions.R_Erdos342_erdos_342_parts_iii_R1

-- Credit: @Oceanswave
/-! Reciprocal-growth zero upper density criterion (`Erdos342.erdos_342.parts.iii.R1.H1`). -/

open Filter
open scoped Topology Classical

theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_iii_R1.H1 := by
  intro a hmono hgrowth
  unfold Set.upperDensity
  apply Filter.Tendsto.limsup_eq
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℕ := ⌈2 / ε⌉₊ + 1
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hMlt : 1 / (M : ℝ) < ε / 2 := by
    have h1 : 2 / ε < (M : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (show ⌈2 / ε⌉₊ < M by omega))
    rw [div_lt_iff₀ hMpos]
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hgrowth M)
  let B : ℕ := max 1 (⌈2 * ((N0 + 1 : ℕ) : ℝ) / ε⌉₊ + 1)
  refine ⟨B, fun b hb => ?_⟩
  have hbpos : 0 < b := lt_of_lt_of_le (by omega) hb
  have hbposR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hbpos
  have hpd_nonneg : 0 ≤ (Set.range a).partialDensity Set.univ b := by
    unfold Set.partialDensity; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hpd_nonneg]
  unfold Set.partialDensity
  have hden : (Set.univ ∩ Set.Iio b).ncard = b := by
    rw [Set.univ_inter]
    have heq : Set.Iio b = (Finset.range b : Set ℕ) := by ext x; simp
    rw [heq, Set.ncard_coe_finset, Finset.card_range]
  have hnum_sub : (Set.range a ∩ Set.univ) ∩ Set.Iio b ⊆
      a '' (Finset.range (N0 + b / M + 1) : Set ℕ) := by
    rintro x ⟨⟨⟨n, rfl⟩, _⟩, hxb⟩
    refine ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
    by_cases hn : n < N0
    · exact Nat.lt_of_lt_of_le hn ((Nat.le_add_right N0 (b / M)).trans (Nat.le_succ _))
    · have hMn : M * n ≤ a n := hN0 n (by omega)
      have hxb' : a n < b := hxb
      have hle : n ≤ b / M := (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr (by rw [mul_comm]; omega)
      omega
  have hnum_le : ((Set.range a ∩ Set.univ) ∩ Set.Iio b).ncard ≤ N0 + b / M + 1 := by
    calc ((Set.range a ∩ Set.univ) ∩ Set.Iio b).ncard
        ≤ (a '' (Finset.range (N0 + b / M + 1) : Set ℕ)).ncard :=
          Set.ncard_le_ncard hnum_sub ((Finset.range _).finite_toSet.image a)
      _ ≤ (Finset.range (N0 + b / M + 1) : Set ℕ).ncard :=
          Set.ncard_image_le (Finset.range _).finite_toSet
      _ = N0 + b / M + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]
  rw [hden]
  have hnumR : (((Set.range a ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) ≤
      ((N0 + 1 : ℕ) : ℝ) + ((b / M : ℕ) : ℝ) := by
    have : ((Set.range a ∩ Set.univ) ∩ Set.Iio b).ncard ≤ (N0 + 1) + b / M := by omega
    exact_mod_cast this
  have hdivM : ((b / M : ℕ) : ℝ) ≤ (b : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hMpos]
    exact_mod_cast Nat.div_mul_le_self b M
  have hN0b : ((N0 + 1 : ℕ) : ℝ) / (b : ℝ) < ε / 2 := by
    have hb_gt : 2 * ((N0 + 1 : ℕ) : ℝ) / ε < (b : ℝ) := by
      have h1 : ⌈2 * ((N0 + 1 : ℕ) : ℝ) / ε⌉₊ < b := by omega
      exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
    rw [div_lt_iff₀ hbposR]
    have h2 := (div_lt_iff₀ hε).mp hb_gt
    linarith
  calc (((Set.range a ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) / (b : ℝ)
      ≤ (((N0 + 1 : ℕ) : ℝ) + (b : ℝ) / (M : ℝ)) / (b : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hbposR.le
    _ = ((N0 + 1 : ℕ) : ℝ) / (b : ℝ) + 1 / (M : ℝ) := by
        rw [add_div, div_div, mul_comm (M : ℝ) (b : ℝ), ← div_div, div_self hbposR.ne']
    _ < ε / 2 + ε / 2 := add_lt_add hN0b hMlt
    _ = ε := by ring
