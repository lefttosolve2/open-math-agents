import OMAStatements.S_arxiv_2407_19999
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_19999.main := by
  intro R M N _ _ _ _ _ _ _ _ _
  ext r
  constructor
  · rintro ⟨n, a, b, h⟩
    refine ⟨⟨n, a.comp (LinearMap.inl R M N), (LinearMap.fst R M N).comp b, fun x => ?_⟩,
      ⟨n, a.comp (LinearMap.inr R M N), (LinearMap.snd R M N).comp b, fun x => ?_⟩⟩
    · simp [h]
    · simp [h]
  · rintro ⟨⟨n1, a1, b1, h1⟩, ⟨n2, a2, b2, h2⟩⟩
    let E : ((Fin n1 → R) × (Fin n2 → R)) ≃ₗ[R] (Fin (n1 + n2) → R) :=
      (LinearEquiv.sumArrowLequivProdArrow (Fin n1) (Fin n2) R R).symm.trans
        (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)
    refine ⟨n1 + n2, (E : _ →ₗ[R] _).comp (LinearMap.prodMap a1 a2),
      (LinearMap.prodMap b1 b2).comp (E.symm : _ →ₗ[R] _), fun x => ?_⟩
    obtain ⟨x, y⟩ := x
    simp [h1, h2]
