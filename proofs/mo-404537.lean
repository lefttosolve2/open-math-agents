import OMAStatements.S_mo_404537
import Mathlib

open Matrix Matrix.ProjGenLinGroup Matrix.SpecialLinearGroup

theorem OMA.solution : type_of% @OMA.S_mo_404537.main := by
  intro n F _ _ hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hπ : Function.Surjective (ProjGenLinGroup.mk : GL (Fin n) F →* ProjGenLinGroup (Fin n) F) :=
    ProjGenLinGroup.mk_surjective
  have hdet : Function.Surjective (GeneralLinearGroup.det : GL (Fin n) F →* Fˣ) :=
    GeneralLinearGroup.det_surjective
  have key : (ProjectiveSpecialLinearGroup.toPGL (n := Fin n) (R := F)).range.comap
      (ProjGenLinGroup.mk : GL (Fin n) F →* ProjGenLinGroup (Fin n) F)
      = (powMonoidHom n : Fˣ →* Fˣ).range.comap GeneralLinearGroup.det := by
    ext g
    simp only [Subgroup.mem_comap, MonoidHom.mem_range, powMonoidHom_apply]
    constructor
    · rintro ⟨Y, hY⟩
      induction Y using QuotientGroup.induction_on with | H X =>
      rw [ProjectiveSpecialLinearGroup.toPGL_mk, ProjGenLinGroup.mk_eq_mk_iff] at hY
      obtain ⟨u, hu⟩ := hY
      refine ⟨u, ?_⟩
      have h := congrArg GeneralLinearGroup.det hu
      simpa using h
    · rintro ⟨u, hu⟩
      have hr : u⁻¹ ^ Fintype.card (Fin n) * GeneralLinearGroup.det g = 1 := by
        rw [← hu]; simp
      simp only [Units.ext_iff, Units.val_mul, Units.val_pow_eq_pow_val,
        GeneralLinearGroup.val_det_apply, ← Matrix.det_smul g.1 (u⁻¹).1, Units.val_one] at hr
      obtain ⟨X, hX⟩ : ∃ X : Matrix.SpecialLinearGroup (Fin n) F,
          (X : Matrix (Fin n) (Fin n) F) = (u⁻¹).1 • g.1 := ⟨⟨(u⁻¹).1 • g.1, hr⟩, rfl⟩
      refine ⟨QuotientGroup.mk X, ?_⟩
      rw [ProjectiveSpecialLinearGroup.toPGL_mk, ProjGenLinGroup.mk_eq_mk_iff]
      refine ⟨u, Units.ext ?_⟩
      simp only [Units.val_mul, coe_GL_coe_matrix, GeneralLinearGroup.coe_scalar, hX]
      simp [← Matrix.mul_smul, ← Matrix.diagonal_smul, Pi.smul_def, smul_eq_mul]
  rw [← Subgroup.index_comap_of_surjective _ hπ, key, Subgroup.index_comap_of_surjective _ hdet,
    IsCyclic.index_powMonoidHom_range, Nat.card_units, Nat.card_eq_fintype_card, Nat.gcd_comm]
