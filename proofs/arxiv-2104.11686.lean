import OMAStatements.S_arxiv_2104_11686

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11686.main := by
  classical
  intro σ hσ hfinite p z hp hz
  let s : Finset ℕ := (hfinite z).toFinset
  have mem_s (j : ℕ) : j ∈ s ↔ σ j < z := by simp [s]
  let kernel (t : ℝ) := (z - t) ^ (p - 1)
  let term (j : ℕ) : ℝ → ℝ := (Ioi (σ j)).indicator kernel
  have hp' : -1 < p - 1 := by linarith
  have integrableKernel : IntervalIntegrable kernel volume 0 z := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := z) (b := 0) hp'
    simpa only [sub_self, sub_zero] using h.comp_sub_left z
  have integrableTerm (j : ℕ) : IntervalIntegrable (term j) volume 0 z :=
    ⟨integrableKernel.1.indicator measurableSet_Ioi,
      integrableKernel.2.indicator measurableSet_Ioi⟩
  have count_eq (t : ℝ) (ht : t ≤ z) :
      S_arxiv_2104_11686.spectralCount σ t = ∑ j ∈ s, if σ j < t then 1 else 0 := by
    unfold S_arxiv_2104_11686.spectralCount
    apply tsum_eq_sum
    intro j hj
    exact if_neg (fun h => hj ((mem_s j).2 (h.trans_le ht)))
  have countIntegral :
      (∫ t in (0 : ℝ)..z, kernel t * S_arxiv_2104_11686.spectralCount σ t) =
        ∑ j ∈ s, ∫ t in (0 : ℝ)..z, term j t := by
    rw [← intervalIntegral.integral_finsetSum (fun j _ => integrableTerm j)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hz.le] at ht
    change kernel t * S_arxiv_2104_11686.spectralCount σ t = ∑ j ∈ s, term j t
    rw [count_eq t ht.2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : σ j < t <;> simp [term, hj]
  have termIntegral (j : ℕ) (hj : j ∈ s) :
      (∫ t in (0 : ℝ)..z, term j t) = (z - σ j) ^ p / p := by
    have hjz := ((mem_s j).1 hj).le
    calc
      (∫ t in (0 : ℝ)..z, term j t) = ∫ t in σ j..z, kernel t := by
        unfold term
        rw [intervalIntegral.integral_of_le hz.le, intervalIntegral.integral_of_le hjz,
          MeasureTheory.integral_indicator measurableSet_Ioi,
          Measure.restrict_restrict measurableSet_Ioi, inter_comm, Ioc_inter_Ioi,
          sup_eq_right.mpr (hσ j)]
      _ = ∫ u in (0 : ℝ)..(z - σ j), u ^ (p - 1) := by
        simpa only [sub_self] using
          intervalIntegral.integral_comp_sub_left (a := σ j) (b := z)
            (fun u : ℝ => u ^ (p - 1)) z
      _ = (z - σ j) ^ p / p := by
        rw [integral_rpow (Or.inl hp'), sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
  change (∑' j, (max (z - σ j) 0) ^ p) =
    p * ∫ t in (0 : ℝ)..z, kernel t * S_arxiv_2104_11686.spectralCount σ t
  rw [tsum_eq_sum (s := s), countIntegral, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [max_eq_left (sub_nonneg.mpr ((mem_s j).1 hj).le), termIntegral j hj]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']
  · intro j hj
    have hjz : z ≤ σ j := le_of_not_gt (fun h => hj ((mem_s j).2 h))
    rw [max_eq_right (sub_nonpos.mpr hjz), Real.zero_rpow hp.ne']
