import OMAStatements.S_mo_14253
import Mathlib

/-!
The statement is false. Sending `g1` to the involution `!![0, 1; 1, 0]` and `g2` to the idempotent
`!![1, 0; 0, 0]` gives a monoid map from `M` to integer matrices which takes five distinct values on
`1, g1, g2, g1 * g2, g2 * g1`. So these five elements of `M` are distinct, and their images in the
monoid algebra form a linearly independent family of five vectors. Four vectors cannot span a
space containing five independent vectors.
-/

open OMA.S_mo_14253 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_14253.main) := by
  rintro ⟨g3, hg3⟩
  have he : Function.Injective (![1, g1, g2, g1 * g2, g2 * g1] : Fin 5 → M) := by
    apply Function.Injective.of_comp (f := PresentedMonoid.lift
      (![!![0, 1; 1, 0], !![1, 0; 0, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℕ)
      (by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide +kernel))
    decide +kernel
  have hli : LinearIndependent ℝ
      (fun i => MonoidAlgebra.basis M ℝ ((![1, g1, g2, g1 * g2, g2 * g1] : Fin 5 → M) i)) :=
    (MonoidAlgebra.basis M ℝ).linearIndependent.comp _ he
  classical
  let v : Fin 4 → MonoidAlgebra ℝ M :=
    ![1, MonoidAlgebra.of ℝ M g1, MonoidAlgebra.of ℝ M g2, g3]
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    obtain ⟨a, b, c, d, rfl⟩ := hg3 r
    have m : ∀ i, v i ∈ Submodule.span ℝ (Set.range v) := fun i =>
      Submodule.subset_span ⟨i, rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ a (m 0)) (Submodule.smul_mem _ b (m 1)))
      (Submodule.smul_mem _ c (m 2))) (Submodule.smul_mem _ d (m 3))
  have h1 := linearIndependent_le_span _ hli (Set.range v) hspan
  have h2 := Fintype.card_range_le v
  rw [Cardinal.mk_fin] at h1
  have h3 : 5 ≤ Fintype.card (Set.range v) := by exact_mod_cast h1
  rw [Fintype.card_fin] at h2
  omega
