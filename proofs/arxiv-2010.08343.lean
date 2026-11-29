import OMAStatements.S_arxiv_2010_08343

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_08343.main := by
  intro F _ _ k r A
  let G := fromCols (1 : Matrix (Fin k) (Fin k) F) A
  let H := fromCols (-Aᵀ) (1 : Matrix (Fin r) (Fin r) F)
  change Function.Surjective H.mulVec ∧
    ∀ c, H *ᵥ c = 0 ↔ ∃ x, x ᵥ* G = c
  have hG (x : Fin k → F) : x ᵥ* G = Sum.elim x (Aᵀ *ᵥ x) := by
    unfold G
    rw [Matrix.vecMul_fromCols, Matrix.vecMul_one, ← Matrix.vecMul_transpose,
      Matrix.transpose_transpose]
  have hH (c : Fin k ⊕ Fin r → F) : H *ᵥ c =
      -(Aᵀ *ᵥ (c ∘ Sum.inl)) + c ∘ Sum.inr := by
    unfold H
    rw [Matrix.fromCols_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
  constructor
  · intro y
    refine ⟨Sum.elim 0 y, ?_⟩
    rw [hH]
    change -(Aᵀ *ᵥ 0) + y = y
    simp
  · intro c
    constructor
    · intro hc
      have hright : c ∘ Sum.inr = Aᵀ *ᵥ (c ∘ Sum.inl) := by
        rw [hH, neg_add_eq_sub, sub_eq_zero] at hc
        exact hc
      refine ⟨c ∘ Sum.inl, ?_⟩
      rw [hG, ← hright]
      funext i
      cases i <;> rfl
    · rintro ⟨x, rfl⟩
      rw [hG, hH]
      change -(Aᵀ *ᵥ x) + (Aᵀ *ᵥ x) = 0
      exact neg_add_cancel _
