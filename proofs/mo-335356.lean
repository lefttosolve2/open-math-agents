import OMAStatements.S_mo_335356
open OMA.S_mo_335356
open UniformSpace

theorem OMA.solution : type_of% @OMA.S_mo_335356.main := by
  intro K L Γ _ _ _ _ _ _ _ s w hw he a
  ext t
  constructor
  · rintro ⟨f, hf, ht⟩
    let u : Valuation L Γ := Valued.extensionValuation.comap f
    have hu : u.comap (algebraMap K L) = Valued.v := by
      ext k
      change Valued.extensionValuation (f (algebraMap K L k)) = Valued.v k
      rw [hf]
      simp
    obtain ⟨i, hi⟩ := (hw u).mp hu
    refine ⟨i, ?_⟩
    change w i a = t
    rw [← hi]
    exact ht
  · rintro ⟨i, rfl⟩
    letI : Valued L Γ := Valued.mk' (w i)
    obtain ⟨e, hk, hv⟩ := he i
    refine ⟨e.toRingHom.comp Completion.coeRingHom, hk, ?_⟩
    change Valued.extensionValuation (e (a : Completion L)) = w i a
    rw [hv]
    simp
    rfl
