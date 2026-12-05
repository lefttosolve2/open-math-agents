import OMAStatements.S_arxiv_2201_04832
import Mathlib

/-!
For `x ∈ (0, y)` the ratio `r = f x / f y` lies in `(0, 1]` by monotonicity of `f`.
Hence `α ↦ r ^ α` is nonincreasing, and it is convex since `r ^ α = exp (log r * α)`.
Multiplying by `b x ≥ 0` and integrating (monotonicity and linearity of the integral)
gives both claims.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_04832.main := by
  intro f b y α₀ hy _ hfpos hmono hb hint
  have hr : ∀ x ∈ Set.Ioo 0 y, 0 < f x / f y ∧ f x / f y ≤ 1 := by
    intro x hx
    have hfy : 0 < f y := hfpos y hy
    exact ⟨div_pos (hfpos x hx.1) hfy, (div_le_one hfy).2 (hmono hx.1 hy hx.2.le)⟩
  constructor
  · intro a ha c hc hac
    simp only [OMA.S_arxiv_2201_04832.normalizedMoment]
    refine MeasureTheory.setIntegral_mono_on (hint c hc) (hint a ha) measurableSet_Ioo ?_
    intro x hx
    simp only [OMA.S_arxiv_2201_04832.momentDensity]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge (hr x hx).1 (hr x hx).2 hac) (hb x hx)
  · refine ⟨convex_Ioi α₀, ?_⟩
    intro a ha c hc s t hs ht hst
    have hm : s * a + t * c ∈ Set.Ioi α₀ := by
      simpa only [smul_eq_mul] using convex_Ioi α₀ ha hc hs ht hst
    simp only [OMA.S_arxiv_2201_04832.normalizedMoment, smul_eq_mul]
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add (MeasureTheory.Integrable.const_mul (hint a ha) s)
        (MeasureTheory.Integrable.const_mul (hint c hc) t)]
    refine MeasureTheory.setIntegral_mono_on (hint _ hm)
      (MeasureTheory.Integrable.add (MeasureTheory.Integrable.const_mul (hint a ha) s)
        (MeasureTheory.Integrable.const_mul (hint c hc) t)) measurableSet_Ioo ?_
    intro x hx
    simp only [OMA.S_arxiv_2201_04832.momentDensity]
    obtain ⟨h0, _⟩ := hr x hx
    have key : (f x / f y) ^ (s * a + t * c) ≤ s * (f x / f y) ^ a + t * (f x / f y) ^ c := by
      rw [Real.rpow_def_of_pos h0, Real.rpow_def_of_pos h0, Real.rpow_def_of_pos h0]
      have h := convexOn_exp.2 (Set.mem_univ (Real.log (f x / f y) * a))
        (Set.mem_univ (Real.log (f x / f y) * c)) hs ht hst
      simp only [smul_eq_mul] at h
      have e : Real.log (f x / f y) * (s * a + t * c)
          = s * (Real.log (f x / f y) * a) + t * (Real.log (f x / f y) * c) := by ring
      have e' : Real.exp (Real.log (f x / f y) * (s * a + t * c))
          = Real.exp (s * (Real.log (f x / f y) * a) + t * (Real.log (f x / f y) * c)) := by
        rw [e]
      linarith [h, e']
    calc (f x / f y) ^ (s * a + t * c) * b x
        ≤ (s * (f x / f y) ^ a + t * (f x / f y) ^ c) * b x :=
          mul_le_mul_of_nonneg_right key (hb x hx)
      _ = s * ((f x / f y) ^ a * b x) + t * ((f x / f y) ^ c * b x) := by ring
