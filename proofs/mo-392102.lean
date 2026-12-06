import OMAStatements.S_mo_392102
import Mathlib

open scoped TensorProduct Matrix

theorem OMA.m392102_eval {S R : Type*} [CommRing S] [CommRing R] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ S) (σ : Fin d → S →+* R) (x : R ⊗[ℤ] S) :
    OMA.S_mo_392102.evaluateAll b σ x =
      (OMA.S_mo_392102.embeddingMatrix b σ) *ᵥ ((b.baseChange R).equivFun x) := by
  unfold OMA.S_mo_392102.evaluateAll OMA.S_mo_392102.embeddingMatrix
  rw [Module.Basis.constr_apply_fintype]
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.of_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem OMA.solution : type_of% @OMA.S_mo_392102.main := by
  intro S R _ _ d b σ
  dsimp only
  refine ⟨?_, ?_⟩
  · intro r s i
    rw [OMA.m392102_eval]
    simp only [Matrix.mulVec, dotProduct, OMA.S_mo_392102.embeddingMatrix, Matrix.of_apply,
      Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul]
    conv_rhs => rw [← b.sum_repr s]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
    ring
  · intro hinj y
    rw [Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩ i
      rw [OMA.m392102_eval, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      exact ⟨_, rfl⟩
    · intro h
      choose c hc using h
      refine ⟨(b.baseChange R).equivFun.symm c, ?_⟩
      rw [OMA.m392102_eval, LinearEquiv.apply_symm_apply]
      funext i
      have hc' : (OMA.S_mo_392102.embeddingMatrix b σ).adjugate *ᵥ y =
          (OMA.S_mo_392102.embeddingMatrix b σ).det • c := by
        funext k; rw [hc k]; rfl
      have hm : (OMA.S_mo_392102.embeddingMatrix b σ) *ᵥ
          ((OMA.S_mo_392102.embeddingMatrix b σ).adjugate *ᵥ y) =
          (OMA.S_mo_392102.embeddingMatrix b σ).det • y := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
          Matrix.one_mulVec]
      rw [hc', Matrix.mulVec_smul] at hm
      have e := congrFun hm i
      simp only [Pi.smul_apply, smul_eq_mul] at e
      exact hinj e
