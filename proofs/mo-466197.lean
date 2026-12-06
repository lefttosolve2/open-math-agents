import OMAStatements.S_mo_466197

theorem OMA.solution : type_of% @OMA.S_mo_466197.main := by
  intro k A _ _ _ d a ha s hs f
  let : Algebra (MvPolynomial (Fin d) k) A := f.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin d) k) A :=
    IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  constructor
  · rintro ⟨_, hfin⟩ x _
    exact Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin d) k) x
  · intro hint
    refine ⟨ha, ?_⟩
    have hs' : Algebra.adjoin (MvPolynomial (Fin d) k) (s : Set A) = ⊤ := by
      apply eq_top_iff.mpr
      have hle : Algebra.adjoin k (s : Set A) ≤
          (Algebra.adjoin (MvPolynomial (Fin d) k) (s : Set A)).restrictScalars k :=
        Algebra.adjoin_le Algebra.subset_adjoin
      intro x _
      exact hle (hs ▸ Algebra.mem_top)
    have hfg : (Algebra.adjoin (MvPolynomial (Fin d) k) (s : Set A)).toSubmodule.FG :=
      fg_adjoin_of_finite s.finite_toSet hint
    rw [hs', Algebra.top_toSubmodule] at hfg
    exact ⟨hfg⟩
