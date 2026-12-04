import OMAStatements.S_arxiv_2510_20533
import Mathlib

/-!
For z in (0, 1), with w = sqrt (1 - z) in (0, 1) and z = (1 - w) (1 + w), the factor equals
1 / (1 + w). Hence it lies in (1/2, 1) and is strictly increasing, since w decreases with z.
For the integral, each (κ s R) ^ 2 lies in (0, 1), so the continuous integrand is at most 1 on
[0, L], the integral is at most L, and (2 π R ^ 2 / L ^ 2) * L = 2 π R ^ 2 / L.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_20533.main := by
  have hform : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      OMA.S_arxiv_2510_20533.curvatureFactor z = 1 / (1 + Real.sqrt (1 - z)) := by
    intro z hz
    have hw2 : Real.sqrt (1 - z) ^ 2 = 1 - z := Real.sq_sqrt (by linarith [hz.2])
    unfold OMA.S_arxiv_2510_20533.curvatureFactor
    rw [div_eq_div_iff hz.1.ne' (by positivity)]
    linear_combination (-1 : ℝ) * hw2
  have hwlt : ∀ z ∈ Set.Ioo (0 : ℝ) 1, Real.sqrt (1 - z) < 1 := by
    intro z hz
    have h := Real.sqrt_lt_sqrt (by linarith [hz.2]) (show 1 - z < 1 by linarith [hz.1])
    rwa [Real.sqrt_one] at h
  have hbound : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      0 < OMA.S_arxiv_2510_20533.curvatureFactor z ∧
        OMA.S_arxiv_2510_20533.curvatureFactor z < 1 := by
    intro z hz
    have hw0 : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr (by linarith [hz.2])
    rw [hform z hz]
    exact ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  refine ⟨?_, hbound, ?_⟩
  · intro a ha b hb hab
    rw [hform a ha, hform b hb]
    have hsq := Real.sqrt_lt_sqrt (by linarith [hb.2]) (show 1 - b < 1 - a by linarith)
    exact one_div_lt_one_div_of_lt (by linarith [Real.sqrt_nonneg (1 - b)]) (by linarith)
  · intro L R κ hL _hR hκ hb
    have hz : ∀ s ∈ Set.Icc 0 L, (κ s * R) ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
      intro s hs
      refine ⟨?_, ?_⟩
      · rw [← sq_abs]
        exact pow_pos (hb s hs).1 2
      · rw [← sq_abs]
        exact pow_lt_one₀ (abs_nonneg _) (hb s hs).2 two_ne_zero
    have hg : ContinuousOn (fun s => (κ s * R) ^ 2) (Set.Icc 0 L) :=
      (hκ.mul continuousOn_const).pow 2
    have hFc : ContinuousOn (fun s => OMA.S_arxiv_2510_20533.curvatureFactor ((κ s * R) ^ 2))
        (Set.Icc 0 L) := by
      unfold OMA.S_arxiv_2510_20533.curvatureFactor
      exact ContinuousOn.div
        (continuousOn_const.sub (Real.continuous_sqrt.comp_continuousOn
          (continuousOn_const.sub hg))) hg (fun s hs => (hz s hs).1.ne')
    have hI : (∫ s in (0 : ℝ)..L, OMA.S_arxiv_2510_20533.curvatureFactor ((κ s * R) ^ 2)) ≤ L := by
      calc (∫ s in (0 : ℝ)..L, OMA.S_arxiv_2510_20533.curvatureFactor ((κ s * R) ^ 2))
          ≤ ∫ s in (0 : ℝ)..L, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hL.le (hFc.intervalIntegrable_of_Icc hL.le)
              intervalIntegrable_const (fun s hs => (hbound _ (hz s hs)).2.le)
        _ = L := by simp
    calc 2 * Real.pi * R ^ 2 / L ^ 2 *
          (∫ s in (0 : ℝ)..L, OMA.S_arxiv_2510_20533.curvatureFactor ((κ s * R) ^ 2))
        ≤ 2 * Real.pi * R ^ 2 / L ^ 2 * L := mul_le_mul_of_nonneg_left hI (by positivity)
      _ = 2 * Real.pi * R ^ 2 / L := by
        rw [div_mul_eq_mul_div, div_eq_div_iff (pow_pos hL 2).ne' hL.ne']
        ring
