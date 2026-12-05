import OMAStatements.S_mo_188333
import Mathlib

/-!
Part 1: if p x differs from q x, by continuity p - q stays within half of |p x - q x| of its value
near x; a measure concentrated near x then gives a nonzero integral of p - q, a contradiction.
Part 2: p (t, s) = max (1 - |t|) 0 * (s * max (1 - |s|) 0) is odd in s, so each line integral is 0.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_188333.main := by
  refine ⟨?_, ?_⟩
  · intro n μ hμ hconc p q hp hpc hq hqc hint
    funext x
    by_contra hne
    have hd : Continuous (fun y => p y - q y) := hp.sub hq
    have hε : 0 < |p x - q x| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨r, hr, hball⟩ := Metric.continuous_iff.mp hd x (|p x - q x| / 2) (by positivity)
    obtain ⟨t, hae⟩ := hconc x r hr
    have hP : IsProbabilityMeasure (μ t) := hμ t
    have hpi : Integrable p (μ t) := hp.integrable_of_hasCompactSupport hpc
    have hqi : Integrable q (μ t) := hq.integrable_of_hasCompactSupport hqc
    have hdi : Integrable (fun y => p y - q y) (μ t) := hpi.sub hqi
    have h0 : ∫ y, (p y - q y) ∂μ t = 0 := by
      rw [integral_sub hpi hqi, hint t, sub_self]
    have h1 : ∫ y, ((p y - q y) - (p x - q x)) ∂μ t = -(p x - q x) := by
      rw [integral_sub hdi (integrable_const _), h0, integral_const]
      simp
    have h2 : ‖∫ y, ((p y - q y) - (p x - q x)) ∂μ t‖ ≤ |p x - q x| / 2 * (μ t).real Set.univ := by
      apply norm_integral_le_of_norm_le_const
      filter_upwards [hae] with y hy
      have h3 := hball y hy
      rw [Real.dist_eq] at h3
      rw [Real.norm_eq_abs]
      exact h3.le
    rw [h1, probReal_univ, mul_one, norm_neg, Real.norm_eq_abs] at h2
    linarith
  · refine ⟨fun z => max (1 - |z.1|) 0 * (z.2 * max (1 - |z.2|) 0), by fun_prop, ?_, ?_, ?_⟩
    · apply HasCompactSupport.intro
        (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))
      rintro ⟨t, s⟩ h
      rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc, ← abs_le, ← abs_le, not_and_or, not_le,
        not_le] at h
      show max (1 - |t|) 0 * (s * max (1 - |s|) 0) = 0
      rcases h with h | h
      · rw [max_eq_right (by linarith : 1 - |t| ≤ 0), zero_mul]
      · rw [max_eq_right (by linarith : 1 - |s| ≤ 0), mul_zero, mul_zero]
    · intro h
      have h1 := congrFun h (0, 1 / 2)
      norm_num at h1
    · intro t
      have hψc : Continuous (fun s : ℝ => s * max (1 - |s|) 0) := by fun_prop
      have hψs : HasCompactSupport (fun s : ℝ => s * max (1 - |s|) 0) := by
        apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1))
        intro s hs
        rw [Set.mem_Icc, ← abs_le, not_le] at hs
        show s * max (1 - |s|) 0 = 0
        rw [max_eq_right (by linarith), mul_zero]
      have hψi : Integrable (fun s : ℝ => s * max (1 - |s|) 0) :=
        hψc.integrable_of_hasCompactSupport hψs
      have hI : ∫ s : ℝ, s * max (1 - |s|) 0 = 0 := by
        have h := integral_neg_eq_self (fun s : ℝ => s * max (1 - |s|) 0) volume
        simp only [abs_neg, neg_mul, integral_neg] at h
        linarith
      refine ⟨hψi.const_mul (max (1 - |t|) 0), ?_⟩
      show ∫ s : ℝ, max (1 - |t|) 0 * (s * max (1 - |s|) 0) = 0
      rw [integral_const_mul, hI, mul_zero]
