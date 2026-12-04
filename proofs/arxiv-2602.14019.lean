import OMAStatements.S_arxiv_2602_14019

namespace OMA.P_arxiv_2602_14019

open OMA.S_arxiv_2602_14019

theorem solution : ∀ (μ A B C D : ℝ) (f : ℝ → ℝ), 0 ≤ μ → μ < 1 / 2 → 0 ≤ A → 0 < B → 0 ≤ C → 0 ≤ D →
    ContinuousOn f (Set.Ici 0) → (∀ t, 0 ≤ t → 0 ≤ f t) →
    (∀ t, 0 ≤ t → f t ≤ A + B * (∫ s in (0 : ℝ)..t, f s / (1 + s) ^ (1 / 2 - μ)) +
      C * (1 + t) ^ D) →
    ∀ t, 0 ≤ t → f t ≤ Real.exp (B / (μ + 1 / 2) * (1 + t) ^ (μ + 1 / 2)) * (A + C * (1 + t) ^ D) := by
  intro μ A B C D f hμ0 hμ1 hA hB hC hD hf_cont hf_nn hf_le T hT
  let M : ℝ := A + C * (1 + T) ^ D
  have hM_nn : 0 ≤ M := by positivity
  let w : ℝ → ℝ := fun s => (1 + s) ^ (1 / 2 - μ)
  let g : ℝ → ℝ := fun s => f s / w s
  have hw_pos : ∀ s, 0 ≤ s → 0 < w s := fun s hs => Real.rpow_pos_of_pos (by linarith) _
  have hw_cont : ContinuousOn w (Set.Ici 0) := by
    intro s hs
    have h1 : ContinuousAt (fun x : ℝ => 1 + x) s := continuous_const.add continuous_id |>.continuousAt
    have h2 : ContinuousAt (fun y : ℝ => y ^ (1 / 2 - μ)) (1 + s) :=
      Real.continuousAt_rpow_const (1 + s) (1 / 2 - μ) (Or.inl (by linarith [Set.mem_Ici.mp hs]))
    exact (h2.comp h1).continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    hf_cont.div hw_cont (fun s hs => (hw_pos s (Set.mem_Ici.mp hs)).ne')
  let I : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s
  let φ : ℝ → ℝ := fun t => B / (μ + 1 / 2) * ((1 + t) ^ (μ + 1 / 2) - 1)
  let G : ℝ → ℝ := fun t => (M + B * I t) * Real.exp (-φ t)
  have hI_cont : ContinuousOn I (Set.Icc 0 T) := by
    have hsub : Set.Icc (0 : ℝ) T ⊆ Set.Ici 0 := fun s hs => hs.1
    have hint : MeasureTheory.IntegrableOn g (Set.uIcc 0 T) MeasureTheory.volume := by
      rw [Set.uIcc_of_le hT]
      exact (hg_cont.mono hsub).integrableOn_Icc
    rw [← Set.uIcc_of_le hT]
    exact intervalIntegral.continuousOn_primitive_interval hint
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) := by
    intro t ht
    have h1 : ContinuousAt (fun x : ℝ => 1 + x) t := continuous_const.add continuous_id |>.continuousAt
    have h2 : ContinuousAt (fun y : ℝ => y ^ (μ + 1 / 2)) (1 + t) :=
      Real.continuousAt_rpow_const (1 + t) (μ + 1 / 2) (Or.inl (by linarith [ht.1]))
    exact ((continuousAt_const.mul ((h2.comp h1).sub continuousAt_const))).continuousWithinAt
  have hG_cont : ContinuousOn G (Set.Icc 0 T) :=
    (continuousOn_const.add (continuousOn_const.mul hI_cont)).mul (Real.continuous_exp.comp_continuousOn hφ_cont.neg)
  have hG_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt G ((B / w t) * (f t - (M + B * I t)) * Real.exp (-φ t)) t := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have h1t_pos : 0 < 1 + t := by linarith
    have hI_deriv : HasDerivAt I (g t) t := by
      have hInt : IntervalIntegrable g MeasureTheory.volume 0 t :=
        (hg_cont.mono (fun s hs => hs.1)).intervalIntegrable_of_Icc ht_pos.le
      have hContAt : ContinuousAt g t := hg_cont.continuousAt (Ici_mem_nhds ht_pos)
      have hMeas :=
        ContinuousOn.stronglyMeasurableAtFilter (μ := MeasureTheory.volume) isOpen_Ioi
          (hg_cont.mono Set.Ioi_subset_Ici_self) t ht_pos
      exact intervalIntegral.integral_hasDerivAt_right hInt hMeas hContAt
    have hφ_deriv : HasDerivAt φ (B / w t) t := by
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
        simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => (1 + x) ^ (μ + 1 / 2))
          ((μ + 1 / 2) * (1 + t) ^ (μ + 1 / 2 - 1)) t := by
        simpa using h1.rpow_const (Or.inl h1t_pos.ne')
      have h3 : HasDerivAt φ (B / (μ + 1 / 2) * ((μ + 1 / 2) * (1 + t) ^ (μ + 1 / 2 - 1))) t :=
        (h2.sub_const 1).const_mul (B / (μ + 1 / 2))
      have heq : B / (μ + 1 / 2) * ((μ + 1 / 2) * (1 + t) ^ (μ + 1 / 2 - 1)) = B / w t := by
        have hμne : μ + 1 / 2 ≠ 0 := by linarith
        have hexp : (1 + t) ^ (μ + 1 / 2 - 1) = (w t)⁻¹ := by
          dsimp only [w]
          rw [← Real.rpow_neg h1t_pos.le]
          congr 1
          ring
        rw [hexp, ← mul_assoc, div_mul_cancel₀ _ hμne, div_eq_mul_inv]
      rwa [heq] at h3
    have hM_deriv : HasDerivAt (fun x => M + B * I x) (B * g t) t :=
      (hI_deriv.const_mul B).const_add M
    have hexp_deriv : HasDerivAt (fun x => Real.exp (-φ x)) (Real.exp (-φ t) * -(B / w t)) t :=
      hφ_deriv.neg.exp
    have hprod := hM_deriv.mul hexp_deriv
    have hder_eq : B * g t * Real.exp (-φ t) + (M + B * I t) * (Real.exp (-φ t) * -(B / w t)) =
        B / w t * (f t - (M + B * I t)) * Real.exp (-φ t) := by
      dsimp only [g]
      ring
    rwa [hder_eq] at hprod
  have hG_le : G T ≤ G 0 := by
    by_cases hT0 : T = 0
    · subst hT0; exact le_rfl
    · have hT_pos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
      have hanti : AntitoneOn G (Set.Icc 0 T) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hG_cont
        · intro t ht
          rw [interior_Icc] at ht
          exact (hG_deriv t ht).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hG_deriv t ht).deriv]
          have hft_le : f t ≤ M + B * I t := by
            have h1 := hf_le t ht.1.le
            have hpow_le : (1 + t) ^ D ≤ (1 + T) ^ D :=
              Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) hD
            have hC_le : C * (1 + t) ^ D ≤ C * (1 + T) ^ D :=
              mul_le_mul_of_nonneg_left hpow_le hC
            dsimp only [M, I, g, w]
            linarith
          have hB_pos : 0 ≤ B / w t := div_nonneg hB.le (hw_pos t ht.1.le).le
          have hexp_pos : 0 ≤ Real.exp (-φ t) := (Real.exp_pos _).le
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos hB_pos (sub_nonpos.mpr hft_le)) hexp_pos
      exact hanti (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
  have hG0 : G 0 = M := by
    simp [G, I, φ]
  rw [hG0] at hG_le
  have hMBI_le : M + B * I T ≤ M * Real.exp (φ T) := by
    have h1 := mul_le_mul_of_nonneg_right hG_le (Real.exp_pos (φ T)).le
    dsimp only [G] at h1
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1
    exact h1
  have hφ_le : φ T ≤ B / (μ + 1 / 2) * (1 + T) ^ (μ + 1 / 2) := by
    dsimp only [φ]
    have hpos : 0 ≤ B / (μ + 1 / 2) := div_nonneg hB.le (by linarith)
    nlinarith
  have hfT : f T ≤ M + B * I T := by
    have := hf_le T hT
    dsimp only [M, I, g, w]
    linarith
  calc f T ≤ M + B * I T := hfT
    _ ≤ M * Real.exp (φ T) := hMBI_le
    _ ≤ M * Real.exp (B / (μ + 1 / 2) * (1 + T) ^ (μ + 1 / 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hφ_le) hM_nn
    _ = Real.exp (B / (μ + 1 / 2) * (1 + T) ^ (μ + 1 / 2)) * (A + C * (1 + T) ^ D) := mul_comm _ _

end OMA.P_arxiv_2602_14019

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_14019.main := OMA.P_arxiv_2602_14019.solution
