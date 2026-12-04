import OMAStatements.S_mo_288318

open OMA.S_mo_288318

private def chartFrame (z : ℂ) : Frame := ⟨(z, 1), by simp⟩

private def curve (z : ℂ) : Total := Quot.mk ChangeFrame (chartFrame z, z)

theorem OMA.solution : type_of% @OMA.S_mo_288318.main := by
  refine ⟨?_, fun _ _ => rfl, by simp [coordinate, testFrame], curve 0, ?_, ?_⟩
  · rintro p q ⟨k, hk, ha, _, hc⟩
    change q.2 = q.1.val.1 ↔ p.2 = p.1.val.1
    rw [hc, ha]
    exact mul_right_inj' hk
  · exact ⟨chartFrame 0, rfl⟩
  · have hframe : Continuous chartFrame := by
      exact (continuous_id.prodMk continuous_const).subtype_mk _
    have hcurve : Continuous curve :=
      continuous_quot_mk.comp (hframe.prodMk continuous_id)
    let punctured : Set ℂ := {0}ᶜ
    have hzero : (0 : ℂ) ∈ closure punctured :=
      (dense_compl_singleton (0 : ℂ)) 0
    apply closure_mono _ (image_closure_subset_closure_image hcurve ⟨0, hzero, rfl⟩)
    rintro _ ⟨z, hz, rfl⟩
    have hnz : z ≠ 0 := hz
    refine ⟨(Units.mk0 z hnz)⁻¹, Quot.sound ?_⟩
    refine ⟨z, hnz, ?_, ?_, ?_⟩
    · simp [chartFrame, torusFrame, testFrame]
    · simp [chartFrame, torusFrame, testFrame, hnz]
    · simp

