import OMAStatements.S_arxiv_1907_08344
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_08344.main := by
  intro R _ _ _ I _ N
  generalize IsLocalRing.maximalIdeal R ^ N = J
  rw [← Module.length_prod]
  let f : (R ⧸ (I ⊓ J)) →ₗ[R] (R ⧸ I) × (R ⧸ J) :=
    (Submodule.mapQ (I ⊓ J) I LinearMap.id (by rw [Submodule.comap_id]; exact inf_le_left)).prod
      (Submodule.mapQ (I ⊓ J) J LinearMap.id (by rw [Submodule.comap_id]; exact inf_le_right))
  apply Module.length_le_of_injective f
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h1 : (Submodule.Quotient.mk x : R ⧸ I) = 0 := congrArg Prod.fst hx
  have h2 : (Submodule.Quotient.mk x : R ⧸ J) = 0 := congrArg Prod.snd hx
  rw [Submodule.Quotient.mk_eq_zero] at h1 h2 ⊢
  exact ⟨h1, h2⟩
