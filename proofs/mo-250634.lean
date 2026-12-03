import OMAStatements.S_mo_250634
import Mathlib

namespace OMA.P_mo_250634

open OMA.S_mo_250634 Filter MeasureTheory Set

/-- Counterexample: take `f t = cos (2 * π * t)` and `x = 0`.
Then `f` is continuous, 1-periodic, and has integral `0` on `[0, 1]`.
For every `N ≥ 1` and every `θ ∈ (0, 1 / (8 * N))`, each angle `2 * π * j * θ` (`0 ≤ j < N`)
lies in `[0, π / 4]`, so `cos (2 * π * j * θ) ≥ 1 / 2` and hence `rotationAverage f N θ 0 ≥ 1 / 2`.
Since `(0, 1 / (8 * N)) ⊆ [0, 1]` has positive Lebesgue measure, any a.e. uniform bound `b N`
must satisfy `1 / 2 ≤ b N` for all `N ≥ 1`, contradicting `b N → 0`. -/
theorem disproof :
    ¬ (∀ f : ℝ → ℝ, Continuous f → Function.Periodic f 1 →
      ∀ x : ℝ, ∃ b : ℕ → ℝ, Tendsto b atTop (nhds 0) ∧
        ∀ N : ℕ, 0 < N →
          ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) 1)),
            |rotationAverage f N θ x - ∫ t in (0 : ℝ)..1, f t| ≤ b N) := by
  intro h
  let f : ℝ → ℝ := fun t => Real.cos (2 * Real.pi * t)
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hf_per : Function.Periodic f 1 := by
    intro t
    dsimp only [f]
    have heq : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
    rw [heq, Real.cos_add_two_pi]
  obtain ⟨b, hb_tend, hb_ae⟩ := h f hf_cont hf_per 0
  -- Compute `∫ t in 0..1, cos (2 * π * t) = 0`.
  have hint : (∫ t in (0 : ℝ)..1, f t) = 0 := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => Real.sin (2 * Real.pi * s) / (2 * Real.pi)) (f t) t := by
      intro t _
      have h1 : HasDerivAt (fun s => 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have h2 := (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t h1
      have h3 := h2.div_const (2 * Real.pi)
      have hne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hval : Real.cos (2 * Real.pi * t) * (2 * Real.pi) / (2 * Real.pi) = f t := by
        dsimp only [f]; field_simp [hne]
      rwa [hval] at h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont.intervalIntegrable 0 1)]
    simp [Real.sin_two_pi]
  -- Show `1 / 2 ≤ b N` for every `N ≥ 1`.
  have hb_ge : ∀ N : ℕ, 0 < N → (1 / 2 : ℝ) ≤ b N := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let I : Set ℝ := Ioo (0 : ℝ) (1 / (8 * (N : ℝ)))
    have hI_sub : I ⊆ Icc (0 : ℝ) 1 := by
      intro θ hθ
      have hle : 1 / (8 * (N : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      exact ⟨le_of_lt hθ.1, le_trans (le_of_lt hθ.2) hle⟩
    have hI_pos : (volume.restrict (Icc (0 : ℝ) 1)) I ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hI_sub, Real.volume_Ioo]
      simp only [sub_zero, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    -- Since the a.e. set has full measure, it meets the positive-measure set `I`.
    have hex : ∃ θ ∈ I, |rotationAverage f N θ 0 - ∫ t in (0 : ℝ)..1, f t| ≤ b N := by
      have hae := hb_ae N hN
      by_contra hnone
      push_neg at hnone
      have hsub : I ⊆ {θ | ¬ |rotationAverage f N θ 0 - ∫ t in (0 : ℝ)..1, f t| ≤ b N} :=
        fun θ hθ => not_le.mpr (hnone θ hθ)
      have hzero : (volume.restrict (Icc (0 : ℝ) 1)) I = 0 :=
        measure_mono_null hsub hae
      exact hI_pos hzero
    obtain ⟨θ, hθI, hθb⟩ := hex
    rw [hint, sub_zero] at hθb
    have havg : (1 / 2 : ℝ) ≤ rotationAverage f N θ 0 := by
      unfold rotationAverage
      rw [le_div_iff₀ hN_pos]
      have hterm : ∀ j ∈ Finset.range N, (1 / 2 : ℝ) ≤ f (0 + (j : ℝ) * θ) := by
        intro j hj
        dsimp only [f]
        rw [zero_add]
        have hjlt : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hj)
        have hang_nonneg : 0 ≤ 2 * Real.pi * ((j : ℝ) * θ) := by
          have : 0 < θ := hθI.1
          positivity
        have hang_le : 2 * Real.pi * ((j : ℝ) * θ) ≤ Real.pi / 3 := by
          have h1 : (j : ℝ) * θ ≤ (N : ℝ) * (1 / (8 * (N : ℝ))) :=
            mul_le_mul (le_of_lt hjlt) (le_of_lt hθI.2) (le_of_lt hθI.1) (le_of_lt hN_pos)
          have h2 : (N : ℝ) * (1 / (8 * (N : ℝ))) = 1 / 8 := by
            field_simp [ne_of_gt hN_pos]
          rw [h2] at h1
          have h3 : 2 * Real.pi * ((j : ℝ) * θ) ≤ 2 * Real.pi * (1 / 8) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          linarith [Real.pi_pos]
        have hcos : Real.cos (Real.pi / 3) ≤ Real.cos (2 * Real.pi * ((j : ℝ) * θ)) :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨hang_nonneg, le_trans hang_le (by linarith [Real.pi_pos])⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            hang_le
        rw [Real.cos_pi_div_three] at hcos
        exact hcos
      calc (1 / 2 : ℝ) * (N : ℝ)
          = ∑ _j ∈ Finset.range N, (1 / 2 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ j ∈ Finset.range N, f (0 + (j : ℝ) * θ) := Finset.sum_le_sum hterm
    have habs : (1 / 2 : ℝ) ≤ |rotationAverage f N θ 0| :=
      le_trans havg (le_abs_self _)
    linarith
  have hev : ∀ᶠ N in atTop, (1 / 2 : ℝ) ≤ b N :=
    eventually_atTop.mpr ⟨1, fun N hN => hb_ge N (by omega)⟩
  have hle : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto hb_tend hev
  linarith

end OMA.P_mo_250634

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250634.main) :=
  OMA.P_mo_250634.disproof
