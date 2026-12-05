import OMAStatements.S_mo_236445

open OMA.S_mo_236445

theorem OMA.solution : type_of% @OMA.S_mo_236445.main := by
  intro m G A _ _ Gi _ Ki g a gi hg ha hG hA
  have hker : g.ker ≤ a.ker := by
    intro w hw
    have he : ∀ᶠ i in Filter.atTop, gi i w = 1 := (hG w).mono fun _ hi =>
      hi.mpr (MonoidHom.mem_ker.mp hw)
    have h := ((hA w).and he).mono fun i ⟨hi, hw'⟩ =>
      hi.mp (hw' ▸ (Ki i).one_mem)
    obtain ⟨_, h⟩ := h.exists
    exact MonoidHom.mem_ker.mpr h
  let φ := QuotientGroup.lift g.ker a hker
  let e := QuotientGroup.quotientKerEquivOfSurjective g hg
  refine ⟨φ.comp e.symm.toMonoidHom, ?_, ?_, ?_⟩
  · exact (QuotientGroup.lift_surjective_of_surjective g.ker a ha hker).comp e.symm.surjective
  · apply MonoidHom.ext
    intro w
    change φ (e.symm (g w)) = a w
    have h : e (QuotientGroup.mk w) = g w := rfl
    rw [← h, e.symm_apply_apply]
    rfl
  · intro w
    have h : e (QuotientGroup.mk w) = g w := rfl
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    change φ (e.symm (g w)) = 1 ↔ _
    rw [← h, e.symm_apply_apply]
    change a w = 1 ↔ _
    exact ⟨fun hw => (hA w).mono fun _ hi => hi.mpr hw,
      fun hw => by
        obtain ⟨_, hi, hw'⟩ := ((hA w).and hw).exists
        exact hi.mp hw'⟩
