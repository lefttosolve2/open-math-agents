import OMAStatements.S_mo_353560
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_353560.main := by
  intro Z X _ _ _ _ ν μ _ O A T base slice dense meas pos lt inv proj vol orbit cont onto hit
  constructor
  · intro x y
    obtain ⟨s,z,rfl⟩ := onto y
    have incl : slice s '' range (fun n => O n (base x)) ⊆ range (fun t => T t x) := by
      rintro _ ⟨_, ⟨n,rfl⟩, rfl⟩
      exact hit x s n
    exact closure_mono incl (image_closure_subset_closure_image (cont s)
      ⟨z, dense (base x) z, rfl⟩)
  · let B := base ⁻¹' A
    have mb : MeasurableSet B := proj.measurable meas
    have eq : μ B = ν A := proj.measure_preimage meas.nullMeasurableSet
    refine ⟨B, mb, eq.symm ▸ pos, ?_, Measure.absolutelyContinuous_of_le
      Measure.restrict_le_self, ?_⟩
    · rw [prob_compl_eq_one_sub mb, eq]
      exact tsub_pos_of_lt lt
    · intro t
      have stable : T t ⁻¹' B = B := by
        ext x
        obtain ⟨n, hn⟩ := orbit x t
        change base (T t x) ∈ A ↔ base x ∈ A
        rw [hn]
        exact Set.ext_iff.mp (inv n) (base x)
      have h := (vol t).restrict_preimage mb
      rw [stable] at h
      exact h
