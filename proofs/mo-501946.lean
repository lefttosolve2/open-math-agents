import OMAStatements.S_mo_501946
import Mathlib

open MeasureTheory

namespace OMA.P501946

theorem hint {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (g : C(X, ℝ)) : Integrable (fun x => g x) μ :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

noncomputable def lam {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (v : C(X, ℝ)) : C(X, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, v x * f x ∂μ
  map_add' f g := by
    simp only [ContinuousMap.add_apply, mul_add]
    exact integral_add (hint μ (v * f)) (hint μ (v * g))
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← integral_const_mul]
    congr 1
    ext x
    ring

theorem aux1 {V : Type*} [AddCommGroup V] [Module ℝ V] {m r : ℕ} (W : Submodule ℝ V)
    (b : Module.Basis (Fin r) ℝ W) (u : Fin m → V) (l : Fin m → V →ₗ[ℝ] ℝ)
    (hu : ∀ i, u i ∈ W) :
    (1 + Matrix.of fun i j => l i (u j) : Matrix (Fin m) (Fin m) ℝ).det =
      (1 + Matrix.of fun a c => b.repr (∑ i, l i (b c) • (⟨u i, hu i⟩ : W)) a :
        Matrix (Fin r) (Fin r) ℝ).det := by
  have h1 : (Matrix.of fun i j => l i (u j) : Matrix (Fin m) (Fin m) ℝ) =
      (Matrix.of fun i a => l i (b a) : Matrix (Fin m) (Fin r) ℝ) *
        (Matrix.of fun a i => b.repr ⟨u i, hu i⟩ a : Matrix (Fin r) (Fin m) ℝ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have h := congrArg (fun w : W => l i (w : V)) (b.sum_repr ⟨u j, hu j⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have h2 : (Matrix.of fun a c => b.repr (∑ i, l i (b c) • (⟨u i, hu i⟩ : W)) a :
        Matrix (Fin r) (Fin r) ℝ) =
      (Matrix.of fun a i => b.repr ⟨u i, hu i⟩ a : Matrix (Fin r) (Fin m) ℝ) *
        (Matrix.of fun i a => l i (b a) : Matrix (Fin m) (Fin r) ℝ) := by
    ext a c
    simp only [Matrix.mul_apply, Matrix.of_apply, map_sum, map_smul, Finsupp.coe_finset_sum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [h1, h2, Matrix.det_one_add_mul_comm]

theorem aux {V : Type*} [AddCommGroup V] [Module ℝ V] {m n : ℕ}
    (u : Fin m → V) (l : Fin m → V →ₗ[ℝ] ℝ) (u' : Fin n → V) (l' : Fin n → V →ₗ[ℝ] ℝ)
    (h : ∀ f : V, ∑ i, l i f • u i = ∑ j, l' j f • u' j) :
    (1 + Matrix.of fun i j => l i (u j) : Matrix (Fin m) (Fin m) ℝ).det =
      (1 + Matrix.of fun i j => l' i (u' j) : Matrix (Fin n) (Fin n) ℝ).det := by
  have hu : ∀ i, u i ∈ Submodule.span ℝ (Set.range u ∪ Set.range u') :=
    fun i => Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have hu' : ∀ j, u' j ∈ Submodule.span ℝ (Set.range u ∪ Set.range u') :=
    fun j => Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  haveI : FiniteDimensional ℝ (Submodule.span ℝ (Set.range u ∪ Set.range u')) :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range u).union (Set.finite_range u'))
  rw [aux1 _ (Module.finBasis ℝ _) u l hu, aux1 _ (Module.finBasis ℝ _) u' l' hu']
  congr 2
  ext a c
  simp only [Matrix.of_apply]
  congr 2
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul]
  exact h _

end OMA.P501946

theorem OMA.solution : type_of% @OMA.S_mo_501946.main := by
  intro X _ _ _ _ μ _ m n u v u' v' h
  unfold OMA.S_mo_501946.kernelDet
  refine OMA.P501946.aux u (fun i => OMA.P501946.lam μ (v i)) u'
    (fun i => OMA.P501946.lam μ (v' i)) ?_
  intro f
  ext y
  simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  have key : ∀ (k : ℕ) (w z : Fin k → C(X, ℝ)),
      ∑ i, OMA.P501946.lam μ (z i) f * w i y = ∫ x, (∑ i, w i y * z i x) * f x ∂μ := by
    intro k w z
    simp only [Finset.sum_mul]
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_assoc]
      rw [integral_const_mul, mul_comm]
      rfl
    · intro i _
      simp only [mul_assoc]
      exact (OMA.P501946.hint μ (z i * f)).const_mul _
  rw [key, key]
  congr 1
  ext x
  rw [h]
