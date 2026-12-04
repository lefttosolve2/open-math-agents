import OMAStatements.S_mo_303926
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

open OMA.S_mo_303926

theorem OMA.solution : type_of% @OMA.S_mo_303926.main := by
  intro a b t
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (Real.hasDerivAt_cos t).const_mul a
    have h2 := (Real.hasDerivAt_sin t).const_mul b
    have h : HasDerivAt (f a b) (a * -Real.sin t + b * Real.cos t) t := h1.add h2
    have hval : a * -Real.sin t + b * Real.cos t = fp a b t := by simp [fp]
    rwa [hval] at h
  · have h1 := (Real.hasDerivAt_sin t).const_mul (-a)
    have h2 := (Real.hasDerivAt_cos t).const_mul b
    have h : HasDerivAt (fp a b) (-a * Real.cos t + b * -Real.sin t) t := h1.add h2
    have hval : -a * Real.cos t + b * -Real.sin t = -f a b t := by simp [f]; ring
    rwa [hval] at h
  · simp only [f, fp]
    have hsc := Real.sin_sq_add_cos_sq t
    nlinarith
