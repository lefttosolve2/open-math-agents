import OMAStatements.S_mo_392102

namespace OMA.P_mo_392102

open OMA.S_mo_392102
open Module
open scoped TensorProduct Matrix

theorem solution : type_of% @OMA.S_mo_392102.main := by
  intro S R _ _ d b σ
  dsimp only
  set A := embeddingMatrix b σ
  have heval_tmul : ∀ (r : R) (s : S) (i : Fin d), evaluateAll b σ (r ⊗ₜ[ℤ] s) i = σ i s * r := by
    intro r s i
    have hs : s = ∑ j : Fin d, b.repr s j • b j := (b.sum_repr s).symm
    have htmul : r ⊗ₜ[ℤ] s = ∑ j : Fin d, (r * ((b.repr s j : ℤ) : R)) • (b.baseChange R j) := by
      conv_lhs => rw [hs]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [TensorProduct.tmul_smul, Basis.baseChange_apply, TensorProduct.smul_tmul',
        zsmul_eq_mul, mul_comm, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [htmul, map_sum, Finset.sum_apply]
    have hterm : ∀ j : Fin d,
        evaluateAll b σ ((r * ((b.repr s j : ℤ) : R)) • b.baseChange R j) i =
        ((b.repr s j : ℤ) : R) * σ i (b j) * r := by
      intro j
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      unfold evaluateAll
      rw [Basis.constr_basis]
      ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_mul]
    congr 1
    conv_rhs => rw [hs]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zsmul_eq_mul, map_mul, map_intCast]
  refine ⟨heval_tmul, ?_⟩
  intro hinj y
  have hrange_eq : Set.range (evaluateAll b σ) = Set.range (A.mulVec) := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨fun j => (b.baseChange R).repr w j, ?_⟩
      ext i
      have hw : w = ∑ j : Fin d, (b.baseChange R).repr w j • b.baseChange R j :=
        ((b.baseChange R).sum_repr w).symm
      conv_rhs => rw [hw]
      rw [map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      unfold evaluateAll
      rw [Basis.constr_basis]
      dsimp [A, embeddingMatrix]
      ring
    · rintro ⟨x, rfl⟩
      refine ⟨∑ j : Fin d, x j • b.baseChange R j, ?_⟩
      ext i
      rw [map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      unfold evaluateAll
      rw [Basis.constr_basis]
      dsimp [A, embeddingMatrix]
      ring
  rw [hrange_eq]
  constructor
  · rintro ⟨x, rfl⟩ i
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right A.det (x i)
  · intro hdvd
    choose x hx using hdvd
    refine ⟨x, ?_⟩
    have hvec : A.adjugate *ᵥ y = A.det • x := funext hx
    have hmul : A *ᵥ (A.det • x) = A.det • y := by
      rw [← hvec, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [Matrix.mulVec_smul] at hmul
    ext i
    have hi := congr_fun hmul i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact hinj hi

end OMA.P_mo_392102

theorem OMA.solution : type_of% @OMA.S_mo_392102.main :=
  OMA.P_mo_392102.solution
