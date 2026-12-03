import OMAStatements.S_arxiv_2104_11686
import Mathlib

/-!
Only the finitely many `j` with `σ j < z` matter. On `[0, z]` the counting function is the finite
sum of the indicators of `σ j < t`, so the integral is a finite sum of integrals of
`(z - t) ^ (p - 1)` over `(σ j, z]`, each equal to `(z - σ j) ^ p / p`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11686.main := by
  intro σ hσ hfin p z hp hz
  obtain ⟨Fs, hFs⟩ : ∃ Fs : Finset ℕ, Fs = (hfin z).toFinset := ⟨_, rfl⟩
  have memFs : ∀ j, j ∈ Fs ↔ σ j < z := by
    intro j
    rw [hFs]
    exact (hfin z).mem_toFinset
  have hL : ∑' j, (max (z - σ j) 0) ^ p = ∑ j ∈ Fs, (z - σ j) ^ p := by
    rw [tsum_eq_sum (s := Fs)]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [max_eq_left (by linarith [(memFs j).1 hj])]
    · intro j hj
      have hzj : z ≤ σ j := not_lt.1 (fun h => hj ((memFs j).2 h))
      rw [max_eq_right (by linarith), Real.zero_rpow hp.ne']
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ, g = fun t => (z - t) ^ (p - 1) := ⟨_, rfl⟩
  have hcount : ∀ t, t ≤ z →
      (z - t) ^ (p - 1) * OMA.S_arxiv_2104_11686.spectralCount σ t =
        ∑ j ∈ Fs, (Set.Ioi (σ j)).indicator g t := by
    intro t ht
    unfold OMA.S_arxiv_2104_11686.spectralCount
    rw [tsum_eq_sum (s := Fs), Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro j _
      by_cases h : σ j < t
      · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h), if_pos h, mul_one, hgdef]
      · rw [Set.indicator_of_notMem (fun h' => h (Set.mem_Ioi.1 h')), if_neg h, mul_zero]
    · intro j hj
      rw [if_neg]
      intro h
      exact hj ((memFs j).2 (lt_of_lt_of_le h ht))
  have hp1 : -1 < p - 1 := by linarith
  have hg : IntervalIntegrable g MeasureTheory.volume 0 z := by
    have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := z) (b := 0) hp1).comp_sub_left z
    rw [sub_self, sub_zero] at h0
    rw [hgdef]
    exact h0
  have hj : ∀ j ∈ Fs, ∫ t in (0 : ℝ)..z, (Set.Ioi (σ j)).indicator g t = (z - σ j) ^ p / p := by
    intro j hjF
    have hjz : σ j < z := (memFs j).1 hjF
    have hset : Set.Ioi (σ j) ∩ Set.Ioc 0 z = Set.Ioc (σ j) z := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, -, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨h1, by linarith [hσ j], h3⟩
    rw [intervalIntegral.integral_of_le hz.le,
      MeasureTheory.integral_indicator measurableSet_Ioi,
      MeasureTheory.Measure.restrict_restrict measurableSet_Ioi,
      hset, ← intervalIntegral.integral_of_le hjz.le, hgdef,
      intervalIntegral.integral_comp_sub_left (fun u => u ^ (p - 1)) z, sub_self,
      integral_rpow (Or.inl hp1), sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
  have hR : ∫ t in (0 : ℝ)..z, (z - t) ^ (p - 1) * OMA.S_arxiv_2104_11686.spectralCount σ t =
      ∫ t in (0 : ℝ)..z, ∑ j ∈ Fs, (Set.Ioi (σ j)).indicator g t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hz.le] at ht
    exact hcount t ht.2
  rw [hL, hR, intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j hjF
    rw [hj j hjF]
    field_simp
  · intro j _
    exact ⟨hg.1.indicator measurableSet_Ioi, hg.2.indicator measurableSet_Ioi⟩
