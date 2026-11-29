import OMAReductions.R_Erdos749_erdos_749_R1

/-! Choose `k` with `1 / k ≤ ε`; the eventual prefix bound gives the lower density and the
uniform representation cap gives `O(1)`. -/

open Filter Set Pointwise Asymptotics

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos749_erdos_749_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk1 : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    subst this
    have : (0 : ℝ) < 1 / ε := by positivity
    simp at hk; linarith
  obtain ⟨A, C, N0, hC, hN⟩ := h k hk1
  refine ⟨A, ?_, ?_⟩
  · have hkε : 1 / (k : ℝ) ≤ ε := by
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
      rw [div_le_iff₀ hkpos]
      rw [div_lt_iff₀ hε] at hk
      linarith
    have hev : ∀ᶠ N : ℕ in atTop, 1 - 1 / (k : ℝ) ≤ (A + A).partialDensity univ N := by
      filter_upwards [eventually_ge_atTop (max N0 1)] with N hN'
      have hN0 : N0 ≤ N := le_of_max_le_left hN'
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have h1 := hN N hN0
      have e1 : ((A + A) ∩ univ ∩ Iio N).ncard =
          ((Finset.range N).filter (fun n => n ∈ A + A)).card := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext n
        simp [and_comm]
      have e2 : (univ ∩ Iio N : Set ℕ).ncard = N := by
        rw [Set.univ_inter, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
      simp only [Set.partialDensity, e1, e2]
      rw [le_div_iff₀ hNpos]
      exact h1
    have hle : 1 - 1 / (k : ℝ) ≤ (A + A).lowerDensity := by
      unfold Set.lowerDensity
      exact Filter.le_liminf_of_le
        (Filter.isCoboundedUnder_ge_of_le atTop (fun N => Set.partialDensity_le_one _ _ N)) hev
    linarith
  · refine IsBigO.of_bound (C : ℝ) (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, norm_one, mul_one, Real.norm_natCast]
    exact_mod_cast hC n
