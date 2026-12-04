import OMAStatements.S_mo_199848
import Mathlib

-- u is affine in t and in x; differentiate term by term.

open OMA.S_mo_199848 in
theorem OMA.solution : type_of% @OMA.S_mo_199848.main := by
  intro p b s t x
  refine ⟨by unfold u; ring, ?_, ?_⟩
  · have h : HasDerivAt (fun τ : ℝ => (s * Real.sqrt (1 + p ^ 2)) * τ + (p * x + b))
        ((s * Real.sqrt (1 + p ^ 2)) * 1) t :=
      ((hasDerivAt_id t).const_mul (s * Real.sqrt (1 + p ^ 2))).add_const (p * x + b)
    have e : (fun τ : ℝ => u p b s τ x) =
        fun τ : ℝ => (s * Real.sqrt (1 + p ^ 2)) * τ + (p * x + b) := by
      funext τ; unfold u; ring
    rw [e]; simpa using h
  · have h : HasDerivAt (fun y : ℝ => p * y + (b + s * Real.sqrt (1 + p ^ 2) * t)) (p * 1) x :=
      ((hasDerivAt_id x).const_mul p).add_const (b + s * Real.sqrt (1 + p ^ 2) * t)
    have e : (fun y : ℝ => u p b s t y) =
        fun y : ℝ => p * y + (b + s * Real.sqrt (1 + p ^ 2) * t) := by
      funext y; unfold u; ring
    rw [e]; simpa using h
