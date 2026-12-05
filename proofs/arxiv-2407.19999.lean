import OMAStatements.S_arxiv_2407_19999
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_19999.main := by
  intro R M N _ _ _ _ _ _ _ _ _
  ext r
  simp only [OMA.S_arxiv_2407_19999.stableAnnihilator, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, a, b, h⟩
    refine ⟨⟨n, a.comp (LinearMap.inl R M N), (LinearMap.fst R M N).comp b, fun x => ?_⟩,
      ⟨n, a.comp (LinearMap.inr R M N), (LinearMap.snd R M N).comp b, fun y => ?_⟩⟩
    · simp [h]
    · simp [h]
  · rintro ⟨⟨n, a₁, b₁, h₁⟩, ⟨m, a₂, b₂, h₂⟩⟩
    obtain ⟨e⟩ : Nonempty (((Fin n → R) × (Fin m → R)) ≃ₗ[R] (Fin (n + m) → R)) :=
      ⟨(LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) R R).symm ≪≫ₗ
        LinearEquiv.funCongrLeft R R finSumFinEquiv.symm⟩
    refine ⟨n + m, e.toLinearMap.comp (a₁.prodMap a₂),
      (b₁.prodMap b₂).comp e.symm.toLinearMap, fun x => ?_⟩
    rcases x with ⟨x, y⟩
    simp [h₁, h₂]
