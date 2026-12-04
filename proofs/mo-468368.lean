import OMAStatements.S_mo_468368
import Mathlib

open scoped ENNReal NNReal

-- Problem: What is known about gap(A) = ||A|| - r(A) for bounded operators on Hilbert spaces?
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- The spectral radius is attained by a point k of the spectrum. If the norm of A^n is smaller than
-- the n-th power of the norm of A, then |k|^n is at most the norm of A^n, so |k| is smaller than the
-- norm of A. Conversely Gelfand's formula gives an n with the norm of A^n below the n-th power.

theorem OMA.solution : type_of% @OMA.S_mo_468368.main := by
  intro H _ _ _ A
  by_cases hA : A = 0
  · subst hA
    constructor
    · intro h
      have h0 : (0 : ℝ) ≤ (spectralRadius ℂ (0 : H →L[ℂ] H)).toReal := ENNReal.toReal_nonneg
      rw [norm_zero] at h
      linarith
    · rintro ⟨n, hn, h⟩
      rw [zero_pow hn.ne', norm_zero, zero_pow hn.ne'] at h
      exact absurd h (lt_irrefl _)
  · obtain ⟨x, hx⟩ : ∃ x, A x ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hA (ContinuousLinearMap.ext hcon)
    have : Nontrivial H := ⟨⟨x, 0, fun h => hx (by rw [h, map_zero])⟩⟩
    obtain ⟨k, hk, hkr⟩ :=
      spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty (spectrum.nonempty A)
    have hr : (spectralRadius ℂ A).toReal = ‖k‖ := by
      rw [← hkr]; simp
    rw [hr, sub_pos]
    constructor
    · intro h
      have hlim := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius A
      have hlt : spectralRadius ℂ A < (‖A‖₊ : ℝ≥0∞) := by
        rw [← hkr]
        exact ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp (by simpa using h))
      have hev := (hlim.eventually_lt_const hlt).and (Filter.eventually_gt_atTop 0)
      obtain ⟨n, hn, hn0⟩ := hev.exists
      refine ⟨n, hn0, ?_⟩
      have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
      have h1 := ENNReal.rpow_lt_rpow hn hnr
      rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hnr.ne', ENNReal.rpow_one,
        ENNReal.rpow_natCast] at h1
      have h2 : (‖A ^ n‖₊ : ℝ≥0∞) < ((‖A‖₊ ^ n : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_pow]; exact h1
      have h3 : ‖A ^ n‖₊ < ‖A‖₊ ^ n := ENNReal.coe_lt_coe.mp h2
      have h4 := NNReal.coe_lt_coe.mpr h3
      simpa using h4
    · rintro ⟨n, hn, h⟩
      have hmem : k ^ n ∈ spectrum ℂ (A ^ n) := spectrum.pow_mem_pow A n hk
      have hle : ‖k ^ n‖ ≤ ‖A ^ n‖ := spectrum.norm_le_norm_of_mem hmem
      rw [norm_pow] at hle
      exact lt_of_pow_lt_pow_left₀ n (norm_nonneg A) (lt_of_le_of_lt hle h)
