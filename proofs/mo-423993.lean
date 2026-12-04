import OMAStatements.S_mo_423993
import Mathlib
open InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_423993.main := by
  intro r R a b hr hR
  have hlog : Real.log r < Real.log R := Real.log_lt_log hr hR
  refine ⟨fun z hz1 hz2 => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hz1; linarith
    have h1 : HarmonicAt (fun w : ℂ => Real.log ‖w‖) z := analyticAt_id.harmonicAt_log_norm hz0
    have h := (harmonicAt_const (x := z) a).add
      ((h1.sub (harmonicAt_const (x := z) (Real.log r))).const_smul
        (c := (b - a) / (Real.log R - Real.log r)))
    convert h using 1
    funext w
    simp [OMA.S_mo_423993.solution, smul_eq_mul]
  · simp [OMA.S_mo_423993.solution, hz]
  · simp only [OMA.S_mo_423993.solution, hz]
    have hne : Real.log R - Real.log r ≠ 0 := sub_ne_zero.mpr hlog.ne'
    first | (field_simp; ring1) | field_simp
