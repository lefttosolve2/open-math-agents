import OMAStatements.S_arxiv_2010_08343

namespace OMA_arxiv_2010_08343

open Matrix

lemma one_mulVec_entry {F : Type} [Semiring F] {n : ℕ} (v : Fin n → F) (j : Fin n) :
    (∑ l : Fin n, (1 : Matrix (Fin n) (Fin n) F) j l * v l) = v j := by
  simp [Matrix.one_apply]

lemma vecMul_one_entry {F : Type} [Semiring F] {n : ℕ} (v : Fin n → F) (i : Fin n) :
    (∑ a : Fin n, v a * (1 : Matrix (Fin n) (Fin n) F) a i) = v i := by
  simp [Matrix.one_apply]

end OMA_arxiv_2010_08343

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_08343.main := by
  intro F _ _ k r A
  dsimp only
  refine ⟨?_, ?_⟩
  · intro y
    refine ⟨Sum.elim 0 y, ?_⟩
    ext j
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols, Matrix.of_apply,
      OMA_arxiv_2010_08343.one_mulVec_entry]
  · intro c
    constructor
    · intro hc
      refine ⟨fun i => c (.inl i), ?_⟩
      ext idx
      rcases idx with i | j
      · simp [Matrix.vecMul, dotProduct, Matrix.fromCols, Matrix.of_apply,
          OMA_arxiv_2010_08343.vecMul_one_entry]
      · have hcj := congrFun hc j
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols,
          Matrix.of_apply, Pi.zero_apply, Matrix.neg_apply, Matrix.transpose_apply,
          Sum.elim_inl, Sum.elim_inr, OMA_arxiv_2010_08343.one_mulVec_entry] at hcj
        simp only [Matrix.vecMul, dotProduct, Matrix.fromCols, Matrix.of_apply, Sum.elim_inr]
        have heq : (∑ i : Fin k, c (.inl i) * A i j) =
            -(∑ i : Fin k, -A i j * c (.inl i)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [heq]
        exact (eq_neg_of_add_eq_zero_right hcj).symm
    · rintro ⟨x, hx⟩
      ext j
      have h_inl : ∀ i : Fin k, c (.inl i) = x i := by
        intro i
        have hi := congrFun hx (.inl i)
        simpa [Matrix.vecMul, dotProduct, Matrix.fromCols, Matrix.of_apply,
          OMA_arxiv_2010_08343.vecMul_one_entry] using hi.symm
      have h_inr : c (.inr j) = ∑ i : Fin k, x i * A i j := by
        have hj := congrFun hx (.inr j)
        simpa [Matrix.vecMul, dotProduct, Matrix.fromCols, Matrix.of_apply] using hj.symm
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols,
        Matrix.of_apply, Pi.zero_apply, Matrix.neg_apply, Matrix.transpose_apply,
        Sum.elim_inl, Sum.elim_inr, OMA_arxiv_2010_08343.one_mulVec_entry]
      rw [h_inr]
      simp_rw [h_inl]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by ring
