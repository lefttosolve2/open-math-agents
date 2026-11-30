import OMAStatements.S_arxiv_2407_19999

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_19999.main := by
  intro R M N _ _ _ _ _ _ _ _ _
  ext r
  constructor
  · rintro ⟨k, a, b, h⟩
    constructor
    · refine ⟨k, a.comp (LinearMap.inl R M N), (LinearMap.fst R M N).comp b, fun x => ?_⟩
      exact congrArg Prod.fst (h (x, 0))
    · refine ⟨k, a.comp (LinearMap.inr R M N), (LinearMap.snd R M N).comp b, fun y => ?_⟩
      exact congrArg Prod.snd (h (0, y))
  · rintro ⟨⟨m, a, b, hm⟩, ⟨n, c, d, hn⟩⟩
    let e : ((Fin m → R) × (Fin n → R)) ≃ₗ[R] (Fin (m + n) → R) :=
      (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) R R).symm.trans
        (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)
    let inMap := (a.comp (LinearMap.fst R M N)).prod (c.comp (LinearMap.snd R M N))
    let outMap := (b.comp (LinearMap.fst R (Fin m → R) (Fin n → R))).prod
      (d.comp (LinearMap.snd R (Fin m → R) (Fin n → R)))
    refine ⟨m + n, e.toLinearMap.comp inMap, outMap.comp e.symm.toLinearMap, fun x => ?_⟩
    change outMap (e.symm (e (inMap x))) = r • x
    rw [e.symm_apply_apply]
    exact Prod.ext (hm x.1) (hn x.2)
