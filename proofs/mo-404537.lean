import OMAStatements.S_mo_404537

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_404537.main := by
  intro n F _ _ hn
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let P := (ProjectiveSpecialLinearGroup.toPGL (n := Fin n) (R := F)).range
  let D := (powMonoidHom n : Fˣ →* Fˣ).range
  have h : P.comap ProjGenLinGroup.mk = D.comap GeneralLinearGroup.det := by
    ext g
    change ProjGenLinGroup.mk g ∈ P ↔ GeneralLinearGroup.det g ∈ D
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨s, rfl⟩ := Quotient.mk_surjective x
      rw [ProjectiveSpecialLinearGroup.toPGL_mk, ProjGenLinGroup.mk_eq_mk_iff] at hx
      obtain ⟨u, rfl⟩ := hx
      exact ⟨u, by simp [GeneralLinearGroup.det_scalar]⟩
    · rintro ⟨u, hu⟩
      let a := g * GeneralLinearGroup.scalar (Fin n) u⁻¹
      have ha : GeneralLinearGroup.det a = 1 := by
        simp [a, GeneralLinearGroup.det_scalar, ← hu]
      let s : SpecialLinearGroup (Fin n) F :=
        ⟨a.val, by simpa using congrArg Units.val ha⟩
      have hs : SpecialLinearGroup.toGL s = a := Units.ext rfl
      refine ⟨QuotientGroup.mk s, ?_⟩
      rw [ProjectiveSpecialLinearGroup.toPGL_mk, hs]
      simp [a]
  change P.index = _
  rw [← P.index_comap_of_surjective ProjGenLinGroup.mk_surjective, h,
    D.index_comap_of_surjective GeneralLinearGroup.det_surjective]
  change (powMonoidHom n : Fˣ →* Fˣ).range.index = _
  rw [IsCyclic.index_powMonoidHom_range, Nat.gcd_comm, Nat.card_eq_fintype_card,
    Fintype.card_units]
