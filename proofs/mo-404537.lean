import OMAStatements.S_mo_404537
import Mathlib
open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_404537.main := by
  intro n F _ _ hn
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let H : Subgroup Fˣ := (powMonoidHom n : Fˣ →* Fˣ).range
  let ψ : GL (Fin n) F →* Fˣ ⧸ H := (QuotientGroup.mk' H).comp GeneralLinearGroup.det
  have hψ : ψ.comp (GeneralLinearGroup.scalar (Fin n)) = 1 := by
    ext u
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply, ψ, GeneralLinearGroup.det_scalar,
      Fintype.card_fin, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ⟨u, rfl⟩
  let φ := ProjGenLinGroup.lift ψ hψ
  have hker : (ProjectiveSpecialLinearGroup.toPGL (n := Fin n) (R := F)).range = φ.ker := by
    ext g
    induction g using Matrix.ProjGenLinGroup.induction_on with | mk g =>
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker, φ, ProjGenLinGroup.lift_mk, ψ,
      MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨x, hx⟩
      induction x using QuotientGroup.induction_on with | H x =>
      rw [ProjectiveSpecialLinearGroup.toPGL_mk, ProjGenLinGroup.mk_eq_mk_iff] at hx
      obtain ⟨u, hu⟩ := hx
      refine ⟨u, ?_⟩
      rw [← hu, map_mul, SpecialLinearGroup.coeToGL_det, GeneralLinearGroup.det_scalar]
      simp
    · rintro ⟨r, hr⟩
      have hdet : (r⁻¹ ^ Fintype.card (Fin n) * GeneralLinearGroup.det g : Fˣ) = 1 := by
        simp only [Fintype.card_fin, inv_pow]
        rw [← hr]; simp
      have hd : (((r⁻¹ : Fˣ) : F) • (g : Matrix (Fin n) (Fin n) F)).det = 1 := by
        rw [Matrix.det_smul]
        have := congrArg Units.val hdet
        simpa [Units.val_mul, Units.val_pow_eq_pow_val] using this
      obtain ⟨s, hs⟩ : ∃ s : SpecialLinearGroup (Fin n) F,
          (s : Matrix (Fin n) (Fin n) F) = ((r⁻¹ : Fˣ) : F) • (g : Matrix (Fin n) (Fin n) F) :=
        ⟨⟨_, hd⟩, rfl⟩
      refine ⟨QuotientGroup.mk s, ?_⟩
      rw [ProjectiveSpecialLinearGroup.toPGL_mk, ProjGenLinGroup.mk_eq_mk_iff]
      refine ⟨r, Units.ext ?_⟩
      simp only [Units.val_mul, GeneralLinearGroup.coe_scalar]
      change (s : Matrix (Fin n) (Fin n) F) * _ = _
      rw [hs]
      ext i j
      simp [Matrix.mul_apply, Matrix.diagonal]
      field_simp
  have hsurj : Function.Surjective φ := by
    intro y
    induction y using QuotientGroup.induction_on with | H y =>
    obtain ⟨g, hg⟩ := GeneralLinearGroup.det_surjective (n := Fin n) (R := F) y
    exact ⟨ProjGenLinGroup.mk g, by simp [φ, ψ, hg]⟩
  rw [hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
    ← Subgroup.index_eq_card, IsCyclic.index_powMonoidHom_range, Nat.card_eq_fintype_card,
    Fintype.card_units, Nat.gcd_comm]
