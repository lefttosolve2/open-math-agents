import OMAStatements.S_arxiv_2610_33897

open Filter MeasureTheory Set OMA.S_arxiv_2610_33897

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_33897.main := by
  intro Ray _ _ _ _ position _ ν hunif
  let μ : Measure Ray := (ν 0 : Measure Ray)
  let L : ENNReal := optimum position
  have hbad : ∀ n : ℕ, ∃ K : ℕ,
      μ {ξ | ∃ k ≥ K, occupation position k ξ < L - (1 : ENNReal) / ((n : ENNReal) + 1)} ≤
        ((1 / 2 : ENNReal) ^ (n + 2)) := by
    intro n
    have hε_pos : (0 : ENNReal) < (1 : ENNReal) / ((n : ENNReal) + 1) :=
      ENNReal.div_pos one_ne_zero (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
    have htend := hunif _ hε_pos
    have hpow_pos : (0 : ENNReal) < (1 / 2 : ENNReal) ^ (n + 2) :=
      ENNReal.pow_pos (ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top) _
    have hev := htend.eventually (Iio_mem_nhds hpow_pos)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K, hK⟩ := hev
    refine ⟨K, ?_⟩
    have hle : μ {ξ | ∃ k ≥ K, occupation position k ξ < L - (1 : ENNReal) / ((n : ENNReal) + 1)} ≤
        ⨆ m, (ν m : Measure Ray) {ξ | ∃ k ≥ K, occupation position k ξ < L - (1 : ENNReal) / ((n : ENNReal) + 1)} :=
      le_iSup (fun m => (ν m : Measure Ray)
        {ξ | ∃ k ≥ K, occupation position k ξ < L - (1 : ENNReal) / ((n : ENNReal) + 1)}) 0
    exact hle.trans (le_of_lt (hK K le_rfl))
  choose K hK using hbad
  let B : ℕ → Set Ray := fun n =>
    {ξ | ∃ k ≥ K n, occupation position k ξ < L - (1 : ENNReal) / ((n : ENNReal) + 1)}
  have hsum_half : (∑' n : ℕ, (1 / 2 : ENNReal) ^ (n + 2)) = 1 / 2 := by
    have h1 : (∑' n : ℕ, (1 / 2 : ENNReal) ^ (n + 2)) =
        ∑' n : ℕ, (1 / 2 : ENNReal) ^ 2 * (1 / 2 : ENNReal) ^ n :=
      tsum_congr fun n => by rw [pow_add, mul_comm]
    rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hhalf_ne_top : (1 / 2 : ENNReal) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top two_ne_zero
    have hhalf_ne_zero : (1 / 2 : ENNReal) ≠ 0 := (ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top).ne'
    have hsub : (1 : ENNReal) - 1 / 2 = 1 / 2 := by
      have hsum1 : (1 / 2 : ENNReal) + 1 / 2 = 1 := ENNReal.add_halves 1
      calc (1 : ENNReal) - 1 / 2 = (1 / 2 + 1 / 2) - 1 / 2 := by rw [hsum1]
        _ = 1 / 2 := ENNReal.add_sub_cancel_right hhalf_ne_top
    rw [hsub, sq, mul_assoc, ENNReal.mul_inv_cancel hhalf_ne_zero hhalf_ne_top, mul_one]
  have hmeas_lt : μ (⋃ n : ℕ, B n) < 1 := by
    have hhalf_lt1 : (1 / 2 : ENNReal) < 1 := by
      have h := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
      simpa using h
    calc μ (⋃ n : ℕ, B n)
        ≤ ∑' n : ℕ, μ (B n) := measure_iUnion_le B
      _ ≤ ∑' n : ℕ, (1 / 2 : ENNReal) ^ (n + 2) := ENNReal.tsum_le_tsum hK
      _ = 1 / 2 := hsum_half
      _ < 1 := hhalf_lt1
  have hne : (⋃ n : ℕ, B n)ᶜ.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    rw [hempty, measure_univ] at hmeas_lt
    exact lt_irrefl 1 hmeas_lt
  obtain ⟨ξ, hξ⟩ := hne
  refine ⟨ξ, le_antisymm (le_iSup (fun ξ' => liminf (fun k => occupation position k ξ') atTop) ξ) ?_⟩
  have hge : ∀ n : ℕ, L - (1 : ENNReal) / ((n : ENNReal) + 1) ≤ liminf (fun k => occupation position k ξ) atTop := by
    intro n
    have hnotB : ξ ∉ B n := fun h => hξ (Set.mem_iUnion.mpr ⟨n, h⟩)
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    rw [Filter.eventually_atTop]
    refine ⟨K n, fun k hk => ?_⟩
    by_contra hlt
    push_neg at hlt
    exact hnotB ⟨k, hk, hlt⟩
  by_contra hlt
  push_neg at hlt
  have hdiv_ne_top : ∀ n : ℕ, (1 : ENNReal) / ((n : ENNReal) + 1) ≠ ⊤ := fun n =>
    ENNReal.div_ne_top ENNReal.one_ne_top (by simp)
  by_cases hLtop : L = ⊤
  · have h0 := hge 0
    rw [hLtop, ENNReal.top_sub (hdiv_ne_top 0)] at h0
    exact not_le.mpr (hLtop ▸ hlt) h0
  · let y := liminf (fun k => occupation position k ξ) atTop
    have hytop : y ≠ ⊤ := ne_top_of_lt hlt
    have hdiff_pos : 0 < (L - y).toReal :=
      ENNReal.toReal_pos (tsub_pos_iff_lt.mpr hlt).ne' (ENNReal.sub_ne_top hLtop)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hdiff_pos
    have hdiv_lt : (1 : ENNReal) / ((n : ENNReal) + 1) < L - y := by
      have hcast : (1 : ENNReal) / ((n : ENNReal) + 1) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      rw [hcast, ← ENNReal.ofReal_toReal (ENNReal.sub_ne_top hLtop)]
      exact ENNReal.ofReal_lt_ofReal_iff hdiff_pos |>.mpr hn
    have hstep : y < L - (1 : ENNReal) / ((n : ENNReal) + 1) := by
      have hadd : y + (1 : ENNReal) / ((n : ENNReal) + 1) < L := by
        calc y + (1 : ENNReal) / ((n : ENNReal) + 1)
            < y + (L - y) := ENNReal.add_lt_add_left hytop hdiv_lt
          _ = L := add_tsub_cancel_of_le (le_of_lt hlt)
      by_contra hnot
      push_neg at hnot
      have hle_L : (1 : ENNReal) / ((n : ENNReal) + 1) ≤ L :=
        (le_of_lt hdiv_lt).trans tsub_le_self
      have hsum : L ≤ y + (1 : ENNReal) / ((n : ENNReal) + 1) := by
        calc L = L - (1 : ENNReal) / ((n : ENNReal) + 1) + (1 : ENNReal) / ((n : ENNReal) + 1) :=
              (tsub_add_cancel_of_le hle_L).symm
          _ ≤ y + (1 : ENNReal) / ((n : ENNReal) + 1) := add_le_add hnot le_rfl
      exact not_le.mpr hadd hsum
    exact not_le.mpr hstep (hge n)
