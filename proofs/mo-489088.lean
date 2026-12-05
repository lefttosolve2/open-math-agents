import OMAStatements.S_mo_489088

open scoped ComplexOrder
open CStarModule

theorem OMA.solution : type_of% @OMA.S_mo_489088.main := by
  intro A E _ _ _ _ _ _ _ _ P Q hP hQ D Dadj hadj a ha
  refine ⟨?_, ?_⟩
  · intro x h
    set z : E := D ⟨a • (x : E), h⟩ - a • D x with hz
    have hcont : Continuous (fun y : E => (inner A z y : A)) := by
      have : LipschitzWith ⟨‖z‖, norm_nonneg _⟩ (fun y : E => (inner A z y : A)) := by
        refine LipschitzWith.of_dist_le_mul fun y y' => ?_
        rw [dist_eq_norm, dist_eq_norm, ← CStarModule.inner_sub_right]
        exact CStarModule.norm_inner_le E
      exact this.continuous
    have hQz : ∀ y ∈ (Q : Set E), (inner A z y : A) = 0 := by
      intro y hy
      have h1 := hadj ⟨a • (x : E), h⟩ ⟨y, hy⟩
      have h2 := hadj x ⟨y, hy⟩
      simp only at h1 h2
      rw [hz, CStarModule.inner_sub_left, h1, CStarModule.inner_op_smul_left, CStarModule.inner_op_smul_left, h2, sub_self]
    have hclosed : IsClosed {y : E | (inner A z y : A) = 0} := isClosed_eq hcont continuous_const
    have hall : ∀ y : E, (inner A z y : A) = 0 := by
      intro y
      have : closure (Q : Set E) ⊆ {y : E | (inner A z y : A) = 0} :=
        closure_minimal hQz hclosed
      exact this (hQ y)
    have := hall z
    rw [CStarModule.inner_self] at this
    exact sub_eq_zero.mp this
  · intro L
    refine ⟨D ∘ₗ LinearMap.codRestrict P ((L a).toLinearMap ∘ₗ Submodule.subtype (P.comap (L a).toLinearMap ⊓ P)) (fun x => x.2.1)
      - (L a).toLinearMap ∘ₗ D ∘ₗ Submodule.inclusion inf_le_right, fun x => rfl, ?_⟩
    intro C hC
    ext x
    rw [hC x]
    rfl
