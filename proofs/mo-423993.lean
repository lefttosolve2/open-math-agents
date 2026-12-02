import OMAStatements.S_mo_423993
import Mathlib

open InnerProductSpace
open OMA.S_mo_423993 in
theorem OMA.solution : type_of% @OMA.S_mo_423993.main := by
  intro r R a b hr hR
  have hlog : Real.log R - Real.log r ≠ 0 := by
    have := Real.log_lt_log hr hR; linarith
  refine ⟨fun z h1 _ => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hz : z ≠ 0 := by
      intro h; rw [h, norm_zero] at h1; linarith
    have hL : HarmonicAt (fun w : ℂ => Real.log ‖w‖) z :=
      (analyticAt_id).harmonicAt_log_norm (f := id) hz
    have hc := (hL.sub (harmonicAt_const (Real.log r))).const_smul (c := (b-a)/(Real.log R-Real.log r))
    have := (harmonicAt_const a).add hc
    convert this using 1
    funext w
    simp [OMA.S_mo_423993.solution, smul_eq_mul]
  · simp [OMA.S_mo_423993.solution, hz]
  · simp only [OMA.S_mo_423993.solution, hz]
    field_simp
    ring
