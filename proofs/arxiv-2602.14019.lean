import OMAStatements.S_arxiv_2602_14019
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_14019.main := by
  intro μ A B C D f hμ0 hμ1 hA hB hC hD hf hf0 hineq T hT
  have hμp : 0 < μ + 1 / 2 := by linarith
  have hKT : 0 ≤ (1 + T) ^ D := Real.rpow_nonneg (by linarith) D
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = A + C * (1 + T) ^ D := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKdef]; exact add_nonneg hA (mul_nonneg hC hKT)
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ, g = fun s : ℝ => f s / (1 + s) ^ (1 / 2 - μ) := ⟨_, rfl⟩
  have hgt : ∀ s : ℝ, g s = f s / (1 + s) ^ (1 / 2 - μ) := fun s => by rw [hgdef]
  have hineq' : ∀ t : ℝ, 0 ≤ t →
      f t ≤ A + B * (∫ s in (0 : ℝ)..t, g s) + C * (1 + t) ^ D := by
    rw [hgdef]; exact hineq
  have hg : ContinuousOn g (Set.Ici 0) := by
    rw [hgdef]
    refine ContinuousOn.div hf ?_ ?_
    · refine ContinuousOn.rpow_const (by fun_prop) ?_
      intro x hx
      have hx0 : (0 : ℝ) ≤ x := hx
      exact Or.inl (by linarith : (0 : ℝ) < 1 + x).ne'
    · intro x hx
      have hx0 : (0 : ℝ) ≤ x := hx
      exact (Real.rpow_pos_of_pos (by linarith) _).ne'
  have hgint : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable g MeasureTheory.volume 0 t := by
    intro t ht
    exact ContinuousOn.intervalIntegrable_of_Icc ht (hg.mono (fun x hx => hx.1))
  have hstep2 : ∀ t : ℝ, 0 ≤ t → t ≤ T → f t ≤ K + B * ∫ s in (0 : ℝ)..t, g s := by
    intro t ht htT
    have h1 := hineq' t ht
    have h2 : (1 + t) ^ D ≤ (1 + T) ^ D := Real.rpow_le_rpow (by linarith) (by linarith) hD
    have h3 : C * (1 + t) ^ D ≤ C * (1 + T) ^ D := mul_le_mul_of_nonneg_left h2 hC
    rw [hKdef]; linarith
  have hvcont : ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..t, g s) (Set.Icc 0 T) := by
    have hint : MeasureTheory.IntegrableOn g (Set.uIcc 0 T) MeasureTheory.volume := by
      rw [Set.uIcc_of_le hT]
      exact (hg.mono (fun x hx => hx.1)).integrableOn_Icc
    have h := intervalIntegral.continuousOn_primitive_interval hint
    rwa [Set.uIcc_of_le hT] at h
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ → ℝ,
      b = fun t : ℝ => B / (μ + 1 / 2) * (1 + t) ^ (μ + 1 / 2) := ⟨_, rfl⟩
  have hbt : ∀ t : ℝ, b t = B / (μ + 1 / 2) * (1 + t) ^ (μ + 1 / 2) := fun t => by rw [hbdef]
  have hbcont : Continuous b := by
    rw [hbdef]
    refine continuous_const.mul ?_
    refine Continuous.rpow_const (by fun_prop) ?_
    intro x; right; linarith
  have hbderiv : ∀ t : ℝ, 0 < t → HasDerivAt b (B * (1 + t) ^ (μ - 1 / 2)) t := by
    intro t ht
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 t := (hasDerivAt_id t).const_add 1
    have h2 := h1.rpow_const (p := μ + 1 / 2) (Or.inl (by linarith : (0 : ℝ) < 1 + t).ne')
    have h3 := h2.const_mul (B / (μ + 1 / 2))
    have heq : B / (μ + 1 / 2) * (1 * (μ + 1 / 2) * (1 + t) ^ (μ + 1 / 2 - 1)) =
        B * (1 + t) ^ (μ - 1 / 2) := by
      have he : μ + 1 / 2 - 1 = μ - 1 / 2 := by ring
      rw [he]
      field_simp
    rw [heq] at h3
    rw [hbdef]
    exact h3
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ → ℝ,
      w = fun t : ℝ => (K + B * ∫ s in (0 : ℝ)..t, g s) * Real.exp (-(b t)) := ⟨_, rfl⟩
  have hwt : ∀ t : ℝ, w t = (K + B * ∫ s in (0 : ℝ)..t, g s) * Real.exp (-(b t)) :=
    fun t => by rw [hwdef]
  have hwcont : ContinuousOn w (Set.Icc 0 T) := by
    rw [hwdef]
    exact (continuousOn_const.add (continuousOn_const.mul hvcont)).mul
      (Real.continuous_exp.comp hbcont.neg).continuousOn
  have hwderiv : ∀ t : ℝ, 0 < t → HasDerivAt w
      ((B * g t) * Real.exp (-(b t)) + (K + B * ∫ s in (0 : ℝ)..t, g s) *
        (Real.exp (-(b t)) * -(B * (1 + t) ^ (μ - 1 / 2)))) t := by
    intro t ht
    have hv : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, g s) (g t) t := by
      refine intervalIntegral.integral_hasDerivAt_right (hgint t ht.le) ?_ ?_
      · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
          (hg.mono Set.Ioi_subset_Ici_self) t ht
      · exact hg.continuousAt (Ici_mem_nhds ht)
    have h1 : HasDerivAt (fun u : ℝ => K + B * ∫ s in (0 : ℝ)..u, g s) (B * g t) t :=
      (hv.const_mul B).const_add K
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-(b u)))
        (Real.exp (-(b t)) * -(B * (1 + t) ^ (μ - 1 / 2))) t :=
      (hbderiv t ht).neg.exp
    rw [hwdef]
    exact h1.mul h2
  have hwanti : AntitoneOn w (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hwcont ?_ ?_
    · rw [interior_Icc]
      intro t ht
      exact (hwderiv t ht.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht0 : 0 < t := ht.1
      rw [(hwderiv t ht0).deriv]
      have h2 := hstep2 t ht0.le ht.2.le
      have h1t : (0 : ℝ) ≤ 1 + t := by linarith
      have hpos : 0 < (1 + t) ^ (μ - 1 / 2) := Real.rpow_pos_of_pos (by linarith) _
      have hgt' : g t = f t * (1 + t) ^ (μ - 1 / 2) := by
        have he : -(1 / 2 - μ) = μ - 1 / 2 := by ring
        rw [hgt, div_eq_mul_inv, ← Real.rpow_neg h1t, he]
      have hE : 0 < Real.exp (-(b t)) := Real.exp_pos _
      rw [hgt']
      have hrw : B * (f t * (1 + t) ^ (μ - 1 / 2)) * Real.exp (-(b t)) +
          (K + B * ∫ s in (0 : ℝ)..t, g s) *
            (Real.exp (-(b t)) * -(B * (1 + t) ^ (μ - 1 / 2))) =
          (B * (1 + t) ^ (μ - 1 / 2) * Real.exp (-(b t))) *
            (f t - (K + B * ∫ s in (0 : ℝ)..t, g s)) := by ring
      rw [hrw]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg hB.le hpos.le) hE.le) (by linarith)
  have hw0T : w T ≤ w 0 := hwanti (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
  have hw0 : w 0 ≤ K := by
    rw [hwt, intervalIntegral.integral_same, mul_zero, add_zero]
    have hb0 : 0 ≤ b 0 := by
      rw [hbt]
      have : 0 ≤ ((1 : ℝ) + 0) ^ (μ + 1 / 2) := Real.rpow_nonneg (by norm_num) _
      exact mul_nonneg (div_nonneg hB.le hμp.le) this
    have hle : Real.exp (-(b 0)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc K * Real.exp (-(b 0)) ≤ K * 1 := mul_le_mul_of_nonneg_left hle hK0
      _ = K := mul_one K
  have hfin : K + B * ∫ s in (0 : ℝ)..T, g s ≤ Real.exp (b T) * K := by
    have h1 : (K + B * ∫ s in (0 : ℝ)..T, g s) * Real.exp (-(b T)) ≤ K := by
      have h := hw0T.trans hw0
      rw [hwt] at h
      exact h
    have h2 : Real.exp (-(b T)) * Real.exp (b T) = 1 := by
      rw [← Real.exp_add]; simp
    calc K + B * ∫ s in (0 : ℝ)..T, g s
        = ((K + B * ∫ s in (0 : ℝ)..T, g s) * Real.exp (-(b T))) * Real.exp (b T) := by
          rw [mul_assoc, h2, mul_one]
      _ ≤ K * Real.exp (b T) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (b T) * K := mul_comm _ _
  have hlast := hstep2 T hT le_rfl
  rw [← hbt, ← hKdef]
  exact hlast.trans hfin
