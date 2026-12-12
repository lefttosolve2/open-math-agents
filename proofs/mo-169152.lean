import OMAStatements.S_mo_169152
import Mathlib

namespace OMA.P_mo_169152

open OMA.S_mo_169152

private lemma main_proof
    (X A B C : Type)
    [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] C)
    (γ : X →⋆ₙₐ[ℂ] A) (δ : X →⋆ₙₐ[ℂ] B)
    (hpb : IsCStarPullback α β γ δ) :
    (∃! χ : pullbackSubalgebra α β →⋆ₙₐ[ℂ] X,
      γ.comp χ = pullbackFst α β ∧
      δ.comp χ = pullbackSnd α β ∧
      χ.comp (comparisonMap α β γ δ hpb.1) = NonUnitalStarAlgHom.id ℂ X ∧
      (comparisonMap α β γ δ hpb.1).comp χ =
        NonUnitalStarAlgHom.id ℂ (pullbackSubalgebra α β)) ∧
    (∀ x : X, γ x = 0 → δ x = 0 → x = 0) ∧
    (∀ a : A, (∃ x : X, γ x = a) ↔ (∃ b : B, α a = β b)) ∧
    (∀ b : B, (∃ x : X, δ x = b) ↔ (∃ a : A, α a = β b)) ∧
    (∀ b : B, β b = 0 ↔ ∃ x : X, γ x = 0 ∧ δ x = b) ∧
    (∀ a : A, α a = 0 ↔ ∃ x : X, δ x = 0 ∧ γ x = a) := by
  let σ : X →⋆ₙₐ[ℂ] pullbackSubalgebra α β := comparisonMap α β γ δ hpb.1
  have hcomm_pb : α.comp (pullbackFst α β) = β.comp (pullbackSnd α β) :=
    NonUnitalStarAlgHom.ext fun p => p.2
  rcases hpb.2 (pullbackSubalgebra α β) (pullbackFst α β) (pullbackSnd α β) hcomm_pb
    with ⟨χ, ⟨hγ_χ, hδ_χ⟩, huniq_χ⟩
  have h_χ_σ : χ.comp σ = NonUnitalStarAlgHom.id ℂ X := by
    rcases hpb.2 X γ δ hpb.1 with ⟨h₀, _, huniq_X⟩
    have h1 : χ.comp σ = h₀ := by
      refine huniq_X (χ.comp σ) ⟨?_, ?_⟩
      · calc
          γ.comp (χ.comp σ) = (γ.comp χ).comp σ := (NonUnitalStarAlgHom.comp_assoc γ χ σ).symm
          _ = (pullbackFst α β).comp σ := by rw [hγ_χ]
          _ = γ := NonUnitalStarAlgHom.ext fun _ => rfl
      · calc
          δ.comp (χ.comp σ) = (δ.comp χ).comp σ := (NonUnitalStarAlgHom.comp_assoc δ χ σ).symm
          _ = (pullbackSnd α β).comp σ := by rw [hδ_χ]
          _ = δ := NonUnitalStarAlgHom.ext fun _ => rfl
    have h2 : NonUnitalStarAlgHom.id ℂ X = h₀ :=
      huniq_X (NonUnitalStarAlgHom.id ℂ X)
        ⟨NonUnitalStarAlgHom.comp_id γ, NonUnitalStarAlgHom.comp_id δ⟩
    exact h1.trans h2.symm
  have h_σ_χ : σ.comp χ = NonUnitalStarAlgHom.id ℂ (pullbackSubalgebra α β) := by
    apply NonUnitalStarAlgHom.ext
    intro p
    apply Subtype.ext
    apply Prod.ext
    · exact DFunLike.congr_fun hγ_χ p
    · exact DFunLike.congr_fun hδ_χ p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨χ, ⟨hγ_χ, hδ_χ, h_χ_σ, h_σ_χ⟩, ?_⟩
    rintro χ' ⟨hγ_χ', hδ_χ', _, _⟩
    exact huniq_χ χ' ⟨hγ_χ', hδ_χ'⟩
  · intro x hγx hδx
    have hσx : σ x = 0 := by
      apply Subtype.ext
      apply Prod.ext
      · exact hγx
      · exact hδx
    have h1 : χ (σ x) = x := DFunLike.congr_fun h_χ_σ x
    rw [← h1, hσx, map_zero]
  · intro a
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨δ x, DFunLike.congr_fun hpb.1 x⟩
    · rintro ⟨b, hab⟩
      exact ⟨χ ⟨(a, b), hab⟩, DFunLike.congr_fun hγ_χ ⟨(a, b), hab⟩⟩
  · intro b
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨γ x, DFunLike.congr_fun hpb.1 x⟩
    · rintro ⟨a, hab⟩
      exact ⟨χ ⟨(a, b), hab⟩, DFunLike.congr_fun hδ_χ ⟨(a, b), hab⟩⟩
  · intro b
    constructor
    · intro hb
      have hmem : α 0 = β b := by
        rw [map_zero, hb]
      exact ⟨χ ⟨(0, b), hmem⟩,
        DFunLike.congr_fun hγ_χ ⟨(0, b), hmem⟩,
        DFunLike.congr_fun hδ_χ ⟨(0, b), hmem⟩⟩
    · rintro ⟨x, hγx, rfl⟩
      have hx : α (γ x) = β (δ x) := DFunLike.congr_fun hpb.1 x
      rw [← hx, hγx, map_zero]
  · intro a
    constructor
    · intro ha
      have hmem : α a = β 0 := by
        rw [ha, map_zero]
      exact ⟨χ ⟨(a, 0), hmem⟩,
        DFunLike.congr_fun hδ_χ ⟨(a, 0), hmem⟩,
        DFunLike.congr_fun hγ_χ ⟨(a, 0), hmem⟩⟩
    · rintro ⟨x, hδx, rfl⟩
      have hx : α (γ x) = β (δ x) := DFunLike.congr_fun hpb.1 x
      rw [hx, hδx, map_zero]

end OMA.P_mo_169152

theorem OMA.solution : type_of% @OMA.S_mo_169152.main := by
  intro X A B C _ _ _ _ α β γ δ hpb
  exact OMA.P_mo_169152.main_proof X A B C α β γ δ hpb
