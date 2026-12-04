import OMAStatements.S_mo_227735
import Mathlib

-- L is affine in each of t, x, y; differentiate term by term.

open OMA.S_mo_227735 in
theorem OMA.solution : type_of% @OMA.S_mo_227735.main := by
  intro a b x y t
  refine ⟨by unfold L; ring, ?_, ?_, ?_⟩
  · have h : HasDerivAt (fun s : ℝ => a * x + b * y + s * max a b) (1 * max a b) t :=
      ((hasDerivAt_id t).mul_const (max a b)).const_add (a * x + b * y)
    simpa [L] using h
  · have h : HasDerivAt (fun s : ℝ => a * s + (b * y + t * max a b)) (a * 1) x :=
      ((hasDerivAt_id x).const_mul a).add_const (b * y + t * max a b)
    have e : (fun s : ℝ => L a b s y t) = fun s : ℝ => a * s + (b * y + t * max a b) := by
      funext s; unfold L; ring
    rw [e]; simpa using h
  · have h : HasDerivAt (fun s : ℝ => b * s + (a * x + t * max a b)) (b * 1) y :=
      ((hasDerivAt_id y).const_mul b).add_const (a * x + t * max a b)
    have e : (fun s : ℝ => L a b x s t) = fun s : ℝ => b * s + (a * x + t * max a b) := by
      funext s; unfold L; ring
    rw [e]; simpa using h
