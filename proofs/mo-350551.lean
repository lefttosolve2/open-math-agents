import OMAStatements.S_mo_350551

open OMA.S_mo_350551

theorem OMA.solution : type_of% @OMA.S_mo_350551.main := by
  intro X _ _ a b hab u L hu
  have hLip : LipschitzWith 1 (clamp a b) :=
    (LipschitzWith.id.const_max a).const_min b
  have hmem (t : ℝ) : clamp a b t ∈ Set.Icc a b :=
    ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩
  have hfix (t : ℝ) (ht : t ∈ Set.Icc a b) : clamp a b t = t := by
    simp [clamp, max_eq_right ht.1, min_eq_right ht.2]
  refine ⟨hLip, hmem, hfix, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  · have hrestrict : LipschitzWith 1
        (fun t => (⟨clamp a b t, hmem t⟩ : Set.Icc a b)) :=
      hLip.subtype_mk hmem
    change LipschitzWith L (fun t => (Set.Icc a b).domRestrict u ⟨clamp a b t, hmem t⟩)
    simpa only [mul_one, Function.comp_def] using hu.to_restrict.comp hrestrict
  · intro t ht
    rw [extension, hfix t ht]
