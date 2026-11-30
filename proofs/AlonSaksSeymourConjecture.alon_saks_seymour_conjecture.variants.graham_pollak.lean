import FormalConjectures.Wikipedia.AlonSaksSeymourConjecture

open SimpleGraph Finset

namespace AlonSaksSeymourConjecture

/-- `K_n` is the edge-disjoint union of the `n - 1` stars `{i} × {j | i < j}`. -/
private lemma upper (n : ℕ) : ∃ A B : Fin (n - 1) → Finset (Fin n),
    IsBicliquePartition (completeGraph (Fin n)) (n - 1) A B := by
  refine ⟨fun i => {⟨i.val, by have := i.isLt; omega⟩},
    fun i => univ.filter (fun j => i.val < j.val), ⟨?_, ?_, ?_⟩⟩
  · intro i
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [mem_singleton] at hx
    simp only [mem_filter, mem_univ, true_and] at hx'
    subst hx
    simp at hx'
  · intro u v
    simp only [completeGraph, top_adj, InBiclique, mem_singleton, mem_filter, mem_univ, true_and]
    constructor
    · intro huv
      have hne := Fin.val_ne_of_ne huv
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact ⟨⟨u.val, by have := v.isLt; omega⟩, Or.inl ⟨Fin.ext rfl, h⟩⟩
      · exact ⟨⟨v.val, by have := u.isLt; omega⟩, Or.inr ⟨h, Fin.ext rfl⟩⟩
    · rintro ⟨i, ⟨h1, h⟩ | ⟨h, h1⟩⟩ heq
      · rw [← heq, h1] at h
        simp at h
      · rw [heq, h1] at h
        simp at h
  · intro u v i j hi hj
    simp only [InBiclique, mem_singleton, mem_filter, mem_univ, true_and, Fin.ext_iff] at hi hj
    apply Fin.ext
    omega

/-- Graham–Pollak (Tverberg's proof): a biclique partition of `K_n` has at least `n - 1`
parts. -/
private lemma lower {n k : ℕ} (A B : Fin k → Finset (Fin n))
    (h : IsBicliquePartition (completeGraph (Fin n)) k A B) : n - 1 ≤ k := by
  by_contra hlt
  have hlt' : k + 1 < n := by omega
  let M : Matrix (Fin (k + 1)) (Fin n) ℝ :=
    fun j a => Fin.cases 1 (fun i => if a ∈ A i then 1 else 0) j
  have hker : LinearMap.ker (Matrix.mulVecLin M) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hlt')
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  have hsum : ∑ a, x a = 0 := by
    have := congrFun hx 0
    simpa [M, Matrix.mulVec, dotProduct] using this
  have hA : ∀ i, ∑ a ∈ A i, x a = 0 := by
    intro i
    have := congrFun hx i.succ
    simpa [M, Matrix.mulVec, dotProduct, Finset.sum_ite_mem] using this
  have hsq : (∑ a, x a) * (∑ a, x a) =
      ∑ p ∈ (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)), x p.1 * x p.2 := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
  have hoff : (univ : Finset (Fin n)).offDiag =
      univ.biUnion (fun i => A i ×ˢ B i ∪ B i ×ˢ A i) := by
    ext ⟨u, v⟩
    simp only [mem_offDiag, mem_univ, true_and, mem_biUnion, mem_union, mem_product]
    have := h.adj_iff u v
    simp only [completeGraph, top_adj, InBiclique] at this
    exact this
  have hdisj : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun i => A i ×ˢ B i ∪ B i ×ˢ A i) := by
    intro i _ j _ hij
    change Disjoint (A i ×ˢ B i ∪ B i ×ˢ A i) (A j ×ˢ B j ∪ B j ×ˢ A j)
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ hi hj
    simp only [mem_union, mem_product] at hi hj
    exact hij (h.unique u v i j hi hj)
  have hT : ∀ i, ∑ p ∈ A i ×ˢ B i ∪ B i ×ˢ A i, x p.1 * x p.2 = 0 := by
    intro i
    have hd : Disjoint (A i ×ˢ B i) (B i ×ˢ A i) := by
      rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      simp only [mem_product] at h1 h2
      exact (Finset.disjoint_left.mp (h.disjoint i)) h1.1 h2.1
    rw [Finset.sum_union hd, Finset.sum_product, Finset.sum_product, ← Finset.sum_mul_sum,
      ← Finset.sum_mul_sum, hA i]
    simp
  have hzero : ∑ a, x a * x a = 0 := by
    have h1 : ∑ p ∈ (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)), x p.1 * x p.2 =
        ∑ p ∈ (univ : Finset (Fin n)).diag, x p.1 * x p.2 +
          ∑ p ∈ (univ : Finset (Fin n)).offDiag, x p.1 * x p.2 := by
      rw [← Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.diag_union_offDiag]
    rw [Finset.sum_diag, hoff, Finset.sum_biUnion hdisj, Finset.sum_eq_zero (fun i _ => hT i),
      add_zero] at h1
    rw [← h1, ← hsq, hsum]
    simp
  apply hx0
  funext a
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_self_nonneg (x a))).mp hzero a
    (mem_univ a)
  simpa using this

theorem solution (n : ℕ) :
    bicliquePartitionNumber (completeGraph (Fin n)) = n - 1 := by
  unfold bicliquePartitionNumber
  apply le_antisymm
  · exact Nat.sInf_le (upper n)
  · refine le_csInf ⟨_, upper n⟩ ?_
    rintro k ⟨A, B, h⟩
    exact lower A B h

end AlonSaksSeymourConjecture

theorem OMA.solution : type_of% @AlonSaksSeymourConjecture.alon_saks_seymour_conjecture.variants.graham_pollak := @AlonSaksSeymourConjecture.solution
