import OMAStatements.S_mo_386231

namespace OMA.S_mo_386231

open scoped Matrix

universe v

private def coreMat {K : Type v} [Field K] (δ s : ℕ) (a b : Fin s → K) :
    Matrix (Interior δ) (Fin s) K :=
  fun r j => a j ^ (r.1.val - (r.2.val + 1)) * b j ^ r.2.val

private def scaleMat {K : Type v} [Field K] (s : ℕ) (a b : Fin s → K) :
    Matrix (Fin s) (Bool × Fin s) K :=
  fun j c => if j = c.2 then (if c.1 then a j else b j) else 0

private lemma interior_eq_mul {K : Type v} [Field K] (δ s : ℕ) (a b : Fin s → K) :
    interior δ s a b = coreMat δ s a b * scaleMat s a b := by
  ext r c
  rcases c with ⟨flag, j⟩
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · simp only [interior, coreMat, scaleMat, ↓reduceIte]
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte, pow_succ]
      ring
    · simp only [↓reduceIte]
      have hsub : r.1.val - r.2.val = (r.1.val - (r.2.val + 1)) + 1 := by
        have hlt : r.2.val < r.1.val := r.2.isLt
        omega
      rw [hsub, pow_succ]
      ring
  · intro i _ hij
    simp [scaleMat, hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma rank_interior_le {K : Type v} [Field K] (δ s : ℕ) (a b : Fin s → K) :
    (interior δ s a b).rank ≤ s := by
  rw [interior_eq_mul]
  calc
    (coreMat δ s a b * scaleMat s a b).rank ≤ (coreMat δ s a b).rank :=
      Matrix.rank_mul_le_left _ _
    _ ≤ Module.finrank K (Fin s → K) := LinearMap.finrank_range_le _
    _ = s := by simp

private lemma rank_boundary_le {K : Type v} [Field K] (δ s : ℕ) (a b : Fin s → K) :
    (boundary δ s a b).rank ≤ 2 * (δ + 1) := by
  rw [← Matrix.rank_transpose (boundary δ s a b)]
  calc
    (boundary δ s a b)ᵀ.rank ≤ Module.finrank K (Boundary δ → K) := LinearMap.finrank_range_le _
    _ = 2 * (δ + 1) := by
      simp [Boundary, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

private lemma rank_fromRows_le {K : Type v} [Field K] {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n] [DecidableEq m₁] [DecidableEq m₂]
    (A : Matrix m₁ n K) (B : Matrix m₂ n K) :
    (Matrix.fromRows A B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.rank_transpose (Matrix.fromRows A B), Matrix.transpose_fromRows,
    ← Matrix.rank_transpose A, ← Matrix.rank_transpose B]
  unfold Matrix.rank
  have hrange : LinearMap.range (Matrix.fromCols Aᵀ Bᵀ).mulVecLin ≤
      LinearMap.range Aᵀ.mulVecLin ⊔ LinearMap.range Bᵀ.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    have hv : (Matrix.fromCols Aᵀ Bᵀ).mulVec v =
        Aᵀ.mulVec (v ∘ Sum.inl) + Bᵀ.mulVec (v ∘ Sum.inr) := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
        Fintype.sum_sum_type]
    change (Matrix.fromCols Aᵀ Bᵀ).mulVec v ∈ _
    rw [hv]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
  calc
    Module.finrank K (LinearMap.range (Matrix.fromCols Aᵀ Bᵀ).mulVecLin)
        ≤ Module.finrank K (↥(LinearMap.range Aᵀ.mulVecLin ⊔ LinearMap.range Bᵀ.mulVecLin)) :=
          Submodule.finrank_mono hrange
    _ ≤ Module.finrank K (LinearMap.range Aᵀ.mulVecLin) +
          Module.finrank K (LinearMap.range Bᵀ.mulVecLin) := by
          linarith [Submodule.finrank_sup_add_finrank_inf_eq
            (LinearMap.range Aᵀ.mulVecLin) (LinearMap.range Bᵀ.mulVecLin)]

private theorem main_v (K : Type v) [Field K] :
    (∀ (a b : Fin 13 → K), (stacked 5 13 a b).rank < 26) ∧
    (∀ (a b : Fin 14 → K), (stacked 5 14 a b).rank < 27) := by
  constructor
  · intro a b
    have h1 := rank_fromRows_le (boundary 5 13 a b) (interior 5 13 a b)
    have h2 := rank_boundary_le (K := K) 5 13 a b
    have h3 := rank_interior_le (K := K) 5 13 a b
    unfold stacked
    omega
  · intro a b
    have h1 := rank_fromRows_le (boundary 5 14 a b) (interior 5 14 a b)
    have h2 := rank_boundary_le (K := K) 5 14 a b
    have h3 := rank_interior_le (K := K) 5 14 a b
    unfold stacked
    omega

end OMA.S_mo_386231

theorem OMA.solution : type_of% @OMA.S_mo_386231.main :=
  OMA.S_mo_386231.main_v
