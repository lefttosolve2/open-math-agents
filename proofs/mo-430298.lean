import OMAStatements.S_mo_430298

open OMA.S_mo_430298
open scoped BigOperators

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_430298.main := by
  intro V _ _ _ K hK r _
  let mkBlock (F : Matrix (Fin (r : ℕ)) (Fin (r : ℕ)) (MatrixAffineMaps K hK ℂ)) :
      MatrixAffineMaps K hK (Matrix (Fin (r : ℕ)) (Fin (r : ℕ)) ℂ) :=
    ⟨fun n x i j a b => (F a b).val n x i j, by
      refine ⟨?_, ?_⟩
      · refine continuous_pi fun i => continuous_pi fun j =>
          continuous_pi fun a => continuous_pi fun b => ?_
        exact (continuous_apply j).comp ((continuous_apply i).comp (F a b).property.1)
      · intro k m n a ha x
        ext i j u v
        have h := congrArg (fun M : Matrix (Fin (m : ℕ)) (Fin (m : ℕ)) ℂ => M i j)
          ((F u v).property.2 k m n a ha x)
        unfold BlockCombine at h ⊢
        simp only [Matrix.sum_apply] at h ⊢
        refine h.trans ?_
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro q _
        rfl⟩
  let takeEntry (F : MatrixAffineMaps K hK (Matrix (Fin (r : ℕ)) (Fin (r : ℕ)) ℂ))
      (a b : Fin (r : ℕ)) : MatrixAffineMaps K hK ℂ :=
    ⟨fun n x i j => F.val n x i j a b, by
      refine ⟨?_, ?_⟩
      · refine continuous_pi fun i => continuous_pi fun j => ?_
        exact (continuous_apply b).comp ((continuous_apply a).comp
          ((continuous_apply j).comp ((continuous_apply i).comp F.property.1)))
      · intro k m n c hc x
        ext i j
        have h := congrArg
          (fun M : Matrix (Fin (m : ℕ)) (Fin (m : ℕ))
            (Matrix (Fin (r : ℕ)) (Fin (r : ℕ)) ℂ) => M i j a b)
          (F.property.2 k m n c hc x)
        simpa only [BlockCombine, Matrix.sum_apply, Matrix.smul_apply] using h⟩
  refine ⟨⟨mkBlock, takeEntry, ?_, ?_⟩, fun _ _ _ _ _ _ _ => rfl⟩
  · intro F
    ext a b
    exact Subtype.ext rfl
  · intro F
    exact Subtype.ext rfl
