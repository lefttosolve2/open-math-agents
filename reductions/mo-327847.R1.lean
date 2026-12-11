import OMAStatements.S_mo_327847
import Mathlib

namespace OMA.R_mo_327847_R1

open OMA.S_mo_327847

/-- Every order automorphism fixes each finite Galois subfield. -/
def H1 : Prop :=
  ∀ (φ : NumberFields ≃o NumberFields) (E : FiniteGaloisIntermediateField ℚ Qbar),
    (φ ⟨E.toIntermediateField, inferInstance⟩).val = E.toIntermediateField

/-- For an order automorphism fixing the finite Galois fields, its action on
all subfields of any one such field is induced by an automorphism of that field. -/
def H2 : Prop :=
  ∀ φ : NumberFields ≃o NumberFields,
    (∀ E : FiniteGaloisIntermediateField ℚ Qbar,
      (φ ⟨E.toIntermediateField, inferInstance⟩).val = E.toIntermediateField) →
    ∀ E : FiniteGaloisIntermediateField ℚ Qbar,
      ∃ τ : E.toIntermediateField ≃ₐ[ℚ] E.toIntermediateField,
        ∀ K : NumberFields, K.val ≤ E.toIntermediateField →
          (φ K).val = (K.val.comap E.toIntermediateField.val).map
            (E.toIntermediateField.val.comp τ.toAlgHom)

theorem main : H1 → H2 → type_of% @OMA.S_mo_327847.main := by
  classical
  intro h₁ h₂ φ
  let : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
  let : IsGalois ℚ Qbar := { to_isSeparable := inferInstance, to_normal := inferInstance }
  let F (K : NumberFields) : Set (Qbar ≃ₐ[ℚ] Qbar) :=
    {σ | (φ K).val = K.val.map σ.toAlgHom}
  have hclosedF (K : NumberFields) : IsClosed (F K) := by
    let : FiniteDimensional ℚ K.val := K.property
    apply isOpen_compl_iff.mp
    refine isOpen_iff_forall_mem_open.mpr fun σ hσ =>
      ⟨(fun δ : Qbar ≃ₐ[ℚ] Qbar => σ * δ) '' K.val.fixingSubgroup.carrier, ?_,
        isOpenMap_mul_left σ _ K.val.fixingSubgroup_isOpen,
        ⟨1, K.val.fixingSubgroup.one_mem, mul_one σ⟩⟩
    rintro _ ⟨δ, hδ, rfl⟩ hmem
    have hfix := (IntermediateField.mem_fixingSubgroup_iff K.val δ).mp hδ
    have hmap : K.val.map (σ * δ).toAlgHom = K.val.map σ.toAlgHom := by
      apply IntermediateField.ext
      intro x
      erw [IntermediateField.mem_map, IntermediateField.mem_map]
      constructor <;> rintro ⟨y, hy, hxy⟩ <;> refine ⟨y, hy, ?_⟩
      · change σ (δ y) = x at hxy
        exact (congrArg (fun z : Qbar => σ z) (hfix y hy)).symm.trans hxy
      · change σ (δ y) = x
        exact (congrArg (fun z : Qbar => σ z) (hfix y hy)).trans hxy
    change (φ K).val = K.val.map (σ * δ).toAlgHom at hmem
    exact hσ (hmem.trans hmap)
  let S (E : FiniteGaloisIntermediateField ℚ Qbar) : Set (Qbar ≃ₐ[ℚ] Qbar) :=
    {σ | ∀ K : NumberFields, K.val ≤ E.toIntermediateField → σ ∈ F K}
  have hclosed (E : FiniteGaloisIntermediateField ℚ Qbar) : IsClosed (S E) := by
    have hS : S E = ⋂ (K : NumberFields) (_ : K.val ≤ E.toIntermediateField), F K := by
      ext σ
      simp [S]
    rw [hS]
    exact isClosed_iInter fun K => isClosed_iInter fun _ => hclosedF K
  have hn (E : FiniteGaloisIntermediateField ℚ Qbar) : (S E).Nonempty := by
    obtain ⟨τ, hτ⟩ := h₂ φ (h₁ φ) E
    refine ⟨τ.liftNormal Qbar, fun K hKE => ?_⟩
    change (φ K).val = K.val.map (τ.liftNormal Qbar).toAlgHom
    rw [hτ K hKE]
    apply IntermediateField.ext
    intro x
    erw [IntermediateField.mem_map, IntermediateField.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, τ.liftNormal_commutes Qbar y⟩
    · rintro ⟨y, hy, hxy⟩
      let z : E.toIntermediateField := ⟨y, hKE hy⟩
      exact ⟨z, hy, (τ.liftNormal_commutes Qbar z).symm.trans hxy⟩
  have hdir : Directed (· ⊇ ·) S := by
    intro E E'
    refine ⟨E ⊔ E', ?_, ?_⟩
    · exact fun _ hσ K hK => hσ K (hK.trans (le_sup_left : E ≤ E ⊔ E'))
    · exact fun _ hσ K hK => hσ K (hK.trans (le_sup_right : E' ≤ E ⊔ E'))
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hdir hn (fun E => (hclosed E).isCompact) hclosed
  refine ⟨σ, fun K => ?_⟩
  let : FiniteDimensional ℚ K.val := K.property
  let E : FiniteGaloisIntermediateField ℚ Qbar := {
    IntermediateField.normalClosure ℚ K.val Qbar with
    finiteDimensional := inferInstance
    isGalois := inferInstance }
  exact Set.mem_iInter.mp hσ E K (IntermediateField.le_normalClosure K.val)

end OMA.R_mo_327847_R1
