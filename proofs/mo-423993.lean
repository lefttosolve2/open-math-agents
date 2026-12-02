import OMAStatements.S_mo_423993
import Mathlib

open InnerProductSpace OMA.S_mo_423993

theorem OMA.solution : type_of% @OMA.S_mo_423993.main := by
  intro r R a b hr hR
  have hL : Real.log R - Real.log r ≠ 0 := by
    have h := Real.log_lt_log hr hR
    linarith
  refine ⟨fun z hz1 hz2 => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz1
      linarith
    have h1 : HarmonicAt (fun w : ℂ => Real.log ‖w‖) z :=
      (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_log_norm hz0
    have h2 := (harmonicAt_const (x := z)
      (a - (b - a) / (Real.log R - Real.log r) * Real.log r)).add
      (h1.const_smul (c := (b - a) / (Real.log R - Real.log r)))
    have hfun : OMA.S_mo_423993.solution r R a b
        = (fun _ : ℂ => a - (b - a) / (Real.log R - Real.log r) * Real.log r)
          + ((b - a) / (Real.log R - Real.log r)) • fun w : ℂ => Real.log ‖w‖ := by
      funext w
      simp only [OMA.S_mo_423993.solution, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    exact h2
  · unfold OMA.S_mo_423993.solution
    rw [hz, sub_self, mul_zero, add_zero]
  · unfold OMA.S_mo_423993.solution
    rw [hz, div_mul_cancel₀ _ hL]
    ring
