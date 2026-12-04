import OMAStatements.S_mo_423993

open OMA.S_mo_423993 InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_423993.main := by
  intro r R a b hr hR
  have hl : Real.log r < Real.log R := Real.log_lt_log hr hR
  refine ⟨?_, ?_, ?_⟩
  · intro z hz _
    have hne : z ≠ 0 := by
      rintro rfl
      simp at hz
      linarith
    have h : HarmonicAt (fun z : ℂ => Real.log ‖z‖) z :=
      analyticAt_id.harmonicAt_log_norm hne
    have hc : HarmonicAt (fun _ : ℂ => Real.log r) z := harmonicAt_const _
    have ha : HarmonicAt (fun _ : ℂ => a) z := harmonicAt_const _
    exact ha.add ((h.sub hc).const_smul (c := (b-a)/(Real.log R-Real.log r)))
  · intro z hz
    simp [OMA.S_mo_423993.solution, hz]
  · intro z hz
    rw [OMA.S_mo_423993.solution, hz, div_mul_cancel₀ _ (sub_ne_zero.mpr hl.ne')]
    ring
