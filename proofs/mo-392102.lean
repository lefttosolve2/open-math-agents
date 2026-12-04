import OMAStatements.S_mo_392102

-- Problem: Simultaneous embeddings of ring of integers into product of rings
-- Upstream: formal-conjectures statements/mo-392102.lean:0 (declaration OMA.S_mo_392102.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
In the base-changed basis `1 ⊗ b_j` of `R ⊗ S`, `evaluateAll x = A (coords x)` with
`A = (σ_i(b_j))`; for `r ⊗ s` the coordinates are `(b.repr s)_j r`, giving `σ_i(s) r`.
Hence the range is `{A c}`. If `y = A c` then `adj(A) y = det(A) c`. Conversely, if
`adj(A) y = det(A) c`, then `det(A) (A c) = A adj(A) y = det(A) y`, and cancelling the
non-zero-divisor `det(A)` gives `y = A c`.
-/

namespace OMA.MO392102
open Module OMA.S_mo_392102
open scoped TensorProduct Matrix

lemma eval_eq {S R : Type*} [CommRing S] [CommRing R] {d : ℕ}
    (b : Basis (Fin d) ℤ S) (σ : Fin d → S →+* R) (x : R ⊗[ℤ] S) :
    evaluateAll b σ x = embeddingMatrix b σ *ᵥ (fun j => (b.baseChange R).repr x j) := by
  ext i
  rw [evaluateAll, Basis.constr_apply, Finsupp.sum_fintype _ _ (fun j => by simp)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    embeddingMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma part1 {S R : Type*} [CommRing S] [CommRing R] {d : ℕ}
    (b : Basis (Fin d) ℤ S) (σ : Fin d → S →+* R) (r : R) (s : S) (i : Fin d) :
    evaluateAll b σ (r ⊗ₜ[ℤ] s) i = σ i s * r := by
  rw [eval_eq]
  simp only [Matrix.mulVec, dotProduct, embeddingMatrix, Matrix.of_apply,
    Basis.baseChange_repr_tmul]
  conv_rhs => rw [← b.sum_repr s]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
  ring

lemma part2 {S R : Type*} [CommRing S] [CommRing R] {d : ℕ}
    (b : Basis (Fin d) ℤ S) (σ : Fin d → S →+* R)
    (hinj : Function.Injective (fun z : R => (embeddingMatrix b σ).det * z))
    (y : Fin d → R) :
    y ∈ Set.range (evaluateAll b σ) ↔
      ∀ i, (embeddingMatrix b σ).det ∣ ((embeddingMatrix b σ).adjugate *ᵥ y) i := by
  set A := embeddingMatrix b σ with hA
  constructor
  · rintro ⟨x, rfl⟩ i
    rw [eval_eq, ← hA, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    exact ⟨_, rfl⟩
  · intro h
    choose c hc using h
    refine ⟨(b.baseChange R).equivFun.symm c, ?_⟩
    rw [eval_eq, ← hA]
    have hrep : (fun j => (b.baseChange R).repr ((b.baseChange R).equivFun.symm c) j) = c := by
      funext j
      have := congrFun ((b.baseChange R).equivFun.apply_symm_apply c) j
      simpa [Basis.equivFun_apply] using this
    rw [hrep]
    funext i
    apply hinj
    have e1 : A.adjugate *ᵥ y = A.det • c := by
      funext j
      rw [hc j]
      simp
    have e2 : A *ᵥ (A.adjugate *ᵥ y) = A.det • y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [e1, Matrix.mulVec_smul] at e2
    have := congrFun e2 i
    simpa using this

theorem solution_main' : type_of% @OMA.S_mo_392102.main := by
  intro S R _ _ d b σ A
  exact ⟨fun r s i => part1 b σ r s i, fun hinj y => part2 b σ hinj y⟩

end OMA.MO392102

theorem OMA.solution : type_of% @OMA.S_mo_392102.main := OMA.MO392102.solution_main'
