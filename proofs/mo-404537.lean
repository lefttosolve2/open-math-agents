import OMAStatements.S_mo_404537

open Matrix Matrix.ProjGenLinGroup
open scoped MatrixGroups

theorem OMA.solution : type_of% @OMA.S_mo_404537.main := by
  intro n F _ _ hn
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let H := (powMonoidHom n : Fˣ →* Fˣ).range
  let q := QuotientGroup.mk' H
  let d : PGL(n, F) →* (Fˣ ⧸ H) :=
    QuotientGroup.lift _ (q.comp GeneralLinearGroup.det) (by
      intro A hA
      rw [GeneralLinearGroup.center_eq_range_scalar] at hA
      obtain ⟨u,rfl⟩ := hA
      change q (GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) u)) = 1
      apply (QuotientGroup.eq_one_iff _).mpr
      exact ⟨u, by simp [GeneralLinearGroup.det_scalar]⟩)
  have hd (A : GL (Fin n) F) : d (mk A) = q (GeneralLinearGroup.det A) := rfl
  have hsurj : Function.Surjective d := by
    intro y
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective H y
    obtain ⟨A,hA⟩ := GeneralLinearGroup.det_surjective (n := Fin n) u
    exact ⟨mk A, by rw [hd,hA]⟩
  have hker : (ProjectiveSpecialLinearGroup.toPGL (n := Fin n) (R := F)).range = d.ker := by
    ext x
    induction x using Matrix.ProjGenLinGroup.induction_on with
    | mk A =>
      change (∃ B : Matrix.ProjectiveSpecialLinearGroup (Fin n) F, B.toPGL = mk A) ↔ d (mk A) = 1
      rw [hd]
      constructor
      · rintro ⟨B,hB⟩
        induction B using QuotientGroup.induction_on with
        | H B =>
          rw [ProjectiveSpecialLinearGroup.toPGL_mk] at hB
          obtain ⟨u,hu⟩ := mk_eq_mk_iff.mp hB
          have he : GeneralLinearGroup.det (SpecialLinearGroup.toGL B) = 1 := by
            apply Units.ext
            exact B.property
          apply (QuotientGroup.eq_one_iff _).mpr
          refine ⟨u, ?_⟩
          rw [← hu, map_mul, he, one_mul, GeneralLinearGroup.det_scalar, Fintype.card_fin]
          rfl
      · intro h
        obtain ⟨u,hu⟩ := (QuotientGroup.eq_one_iff _).mp h
        change u^n = GeneralLinearGroup.det A at hu
        have he : Matrix.det ((u⁻¹ : Fˣ).val • A.val) = 1 := by
          rw [Matrix.det_smul, Fintype.card_fin, ← GeneralLinearGroup.val_det_apply, ← hu,
            ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]
        let B : SpecialLinearGroup (Fin n) F := ⟨(u⁻¹ : Fˣ).val • A.val, he⟩
        refine ⟨QuotientGroup.mk B, ?_⟩
        rw [ProjectiveSpecialLinearGroup.toPGL_mk]
        apply mk_eq_mk_iff.mpr
        refine ⟨u, Units.ext ?_⟩
        change (u⁻¹ : Fˣ).val • A.val * Matrix.scalar (Fin n) u.val = A.val
        simp [← Matrix.mul_smul, ← Matrix.diagonal_smul, Pi.smul_def, smul_eq_mul,
          smul_smul, Units.inv_mul]
  rw [hker]
  change Nat.card (_ ⧸ d.ker) = _
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective d hsurj).toEquiv]
  change H.index = _
  rw [IsCyclic.index_powMonoidHom_range, Nat.card_eq_fintype_card, Fintype.card_units, Nat.gcd_comm]
