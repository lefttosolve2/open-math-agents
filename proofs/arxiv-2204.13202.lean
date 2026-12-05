import OMAStatements.S_arxiv_2204_13202
import Mathlib

namespace Ax220413202

open scoped TensorProduct

theorem main' (k K A : Type*) [Field k] [Field K] [Algebra k K]
    [Ring A] [Algebra K A] [FiniteDimensional K A] (S : Finset A) :
    ∃ K₀ : IntermediateField k K, K₀.FG ∧
      ∃ A₀ : Subalgebra K₀ A, (↑S : Set A) ⊆ A₀ ∧
        ∃ e : (K ⊗[K₀] A₀) ≃ₐ[K] A, ∀ (x : K) (a : A₀), e (x ⊗ₜ a) = x • (a : A) := by
  classical
  obtain ⟨n, ⟨b⟩⟩ : ∃ n : ℕ, Nonempty (Module.Basis (Fin n) K A) :=
    ⟨_, ⟨Module.finBasis K A⟩⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Finset K, Λ =
      (Finset.univ.image (fun p : Fin n × Fin n × Fin n => b.repr (b p.1 * b p.2.1) p.2.2))
      ∪ (Finset.univ.image (fun l : Fin n => b.repr 1 l))
      ∪ ((S ×ˢ (Finset.univ : Finset (Fin n))).image (fun p : A × Fin n => b.repr p.1 p.2)) :=
    ⟨_, rfl⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : IntermediateField k K,
      K₀ = IntermediateField.adjoin k (Λ : Set K) := ⟨_, rfl⟩
  have hfg : K₀.FG := by
    rw [hK₀]
    exact IntermediateField.fg_adjoin_finset Λ
  have hΛK : ∀ x ∈ Λ, x ∈ K₀ := by
    intro x hx
    rw [hK₀]
    exact IntermediateField.subset_adjoin k _ hx
  have hmul : ∀ i j l, b.repr (b i * b j) l ∈ K₀ := by
    intro i j l
    apply hΛK
    rw [hΛ]
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(i, j, l), Finset.mem_univ _, rfl⟩))
  have hone : ∀ l, b.repr 1 l ∈ K₀ := by
    intro l
    apply hΛK
    rw [hΛ]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩))
  have hS : ∀ s ∈ S, ∀ l, b.repr s l ∈ K₀ := by
    intro s hs l
    apply hΛK
    rw [hΛ]
    exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(s, l), Finset.mem_product.mpr ⟨hs, Finset.mem_univ _⟩, rfl⟩)
  refine ⟨K₀, hfg, ?_⟩
  obtain ⟨P, hP⟩ : ∃ P : Submodule K₀ A, P = Submodule.span K₀ (Set.range b) := ⟨_, rfl⟩
  have hbP : ∀ l, b l ∈ P := by
    intro l
    rw [hP]
    exact Submodule.subset_span ⟨l, rfl⟩
  have L : ∀ x : A, (∀ l, b.repr x l ∈ K₀) → x ∈ P := by
    intro x hx
    rw [← b.sum_repr x]
    apply Submodule.sum_mem
    intro l _
    have e : (b.repr x l) • b l = (⟨b.repr x l, hx l⟩ : K₀) • b l := rfl
    rw [e]
    exact Submodule.smul_mem _ _ (hbP l)
  have hPone : (1 : A) ∈ P := L 1 hone
  have hPmul : ∀ x y, x ∈ P → y ∈ P → x * y ∈ P := by
    intro x y hx hy
    rw [hP] at hx hy
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem x y hx hy =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      exact L _ (hmul i j)
    | zero_left y hy =>
      rw [zero_mul]
      exact Submodule.zero_mem _
    | zero_right x hx =>
      rw [mul_zero]
      exact Submodule.zero_mem _
    | add_left x y z hx hy hz h1 h2 =>
      rw [add_mul]
      exact Submodule.add_mem _ h1 h2
    | add_right x y z hx hy hz h1 h2 =>
      rw [mul_add]
      exact Submodule.add_mem _ h1 h2
    | smul_left r x y hx hy h =>
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ r h
    | smul_right r x y hx hy h =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r h
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Subalgebra K₀ A, A₀ = P.toSubalgebra hPone hPmul := ⟨_, rfl⟩
  have hmemA₀ : ∀ x : A, x ∈ A₀ ↔ x ∈ P := by
    intro x
    rw [hA₀]
    rfl
  refine ⟨A₀, fun s hs => (hmemA₀ s).mpr (L s (hS s hs)), ?_⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin n → A₀, ∀ l, (b₀ l : A) = b l :=
    ⟨fun l => ⟨b l, (hmemA₀ _).mpr (hbP l)⟩, fun l => rfl⟩
  have hliK₀ : LinearIndependent K₀ (b : Fin n → A) :=
    b.linearIndependent.restrict_scalars' K₀
  have hcomp : (A₀.val.toLinearMap : A₀ →ₗ[K₀] A) ∘ b₀ = (b : Fin n → A) := by
    funext l
    exact hb₀ l
  have hli₀ : LinearIndependent K₀ b₀ := by
    apply LinearIndependent.of_comp (A₀.val.toLinearMap : A₀ →ₗ[K₀] A)
    rw [hcomp]
    exact hliK₀
  have hsp₀ : ⊤ ≤ Submodule.span K₀ (Set.range b₀) := by
    have hinj : Function.Injective (A₀.val.toLinearMap : A₀ →ₗ[K₀] A) := Subtype.val_injective
    have hmap : (Submodule.span K₀ (Set.range b₀)).map (A₀.val.toLinearMap : A₀ →ₗ[K₀] A)
        = (⊤ : Submodule K₀ A₀).map (A₀.val.toLinearMap : A₀ →ₗ[K₀] A) := by
      rw [Submodule.map_span, ← Set.range_comp, hcomp, ← hP]
      ext x
      simp only [Submodule.mem_map, Submodule.mem_top, true_and]
      constructor
      · intro hx
        exact ⟨⟨x, (hmemA₀ x).mpr hx⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact (hmemA₀ _).mp y.2
    exact (Submodule.map_injective_of_injective hinj hmap).ge
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : Module.Basis (Fin n) K₀ A₀, ∀ l, B₀ l = b₀ l :=
    ⟨Module.Basis.mk hli₀ hsp₀, fun l => Module.Basis.mk_apply hli₀ hsp₀ l⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (K ⊗[K₀] A₀) →ₐ[K] A, ∀ (x : K) (a : A₀),
      φ (x ⊗ₜ a) = algebraMap K A x * (a : A) :=
    ⟨Algebra.TensorProduct.lift (Algebra.ofId K A) A₀.val
      (fun x y => Algebra.commutes x (y : A)), fun x a => rfl⟩
  have hφB : φ.toLinearMap
      = ((Algebra.TensorProduct.basis K B₀).equiv b (Equiv.refl _)).toLinearMap := by
    apply (Algebra.TensorProduct.basis K B₀).ext
    intro l
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Algebra.TensorProduct.basis_apply,
      AlgHom.toLinearMap_apply, hφ, hB₀, hb₀, map_one, one_mul]
    rfl
  have hbij : Function.Bijective φ := by
    have h1 := ((Algebra.TensorProduct.basis K B₀).equiv b (Equiv.refl _)).bijective
    have h2 : (φ : (K ⊗[K₀] A₀) → A)
        = ((Algebra.TensorProduct.basis K B₀).equiv b (Equiv.refl _)) := by
      funext x
      exact congrArg (fun f : (K ⊗[K₀] A₀) →ₗ[K] A => f x) hφB
    rw [h2]
    exact h1
  refine ⟨AlgEquiv.ofBijective φ hbij, fun x a => ?_⟩
  rw [AlgEquiv.ofBijective_apply, hφ, Algebra.smul_def]

end Ax220413202

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_13202.main := fun k K A _ _ _ _ _ _ S => Ax220413202.main' k K A S
