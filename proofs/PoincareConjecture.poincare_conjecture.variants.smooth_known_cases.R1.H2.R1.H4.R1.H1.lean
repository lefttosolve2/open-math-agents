import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1_H4_R1

/-!
Proof of `PoincareConjecture.poincare_conjecture.variants.smooth_known_cases.R1.H2.R1.H4.R1.H1`.

1. **Metrizability**: a compact Hausdorff second-countable space is `T3Space` and hence
   metrizable via `TopologicalSpace.metrizableSpace_of_t3_secondCountable`.
2. **Nonemptiness**: `EuclideanSpace ℝ (Fin (n + 1))` contains the first standard basis vector
   `e₀` of norm `1`, so `sphere 0 1` is nonempty, and applying `hhe.invFun` gives a point in `M`.
3. **Parity split**: direct case analysis on `n ∈ {12, 56, 61}`.
-/

namespace OMA.P_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1_H4_R1_H1

open Metric TopologicalSpace

private lemma sphere_nonempty (n : ℕ) :
    Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let v : EuclideanSpace ℝ (Fin (n + 1)) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (fun i => if i = 0 then 1 else 0)
  have hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin (n + 1), ‖v i‖ ^ 2 = 1 := by
      have hterm : ∀ i : Fin (n + 1), ‖v i‖ ^ 2 = if i = 0 then (1 : ℝ) else 0 := by
        intro i
        by_cases hi : i = 0 <;> simp [v, hi]
      simp_rw [hterm]
      simp
    rw [hsum, Real.sqrt_one]
  exact ⟨⟨v, hv⟩⟩

end OMA.P_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1_H4_R1_H1

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1_H4_R1.H1 := by
  intro n hn M _ _ _ _ _ _ _ hhe
  refine ⟨TopologicalSpace.metrizableSpace_of_t3_secondCountable M, ?_, ?_⟩
  · obtain ⟨x⟩ :=
      OMA.P_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1_H4_R1_H1.sphere_nonempty n
    exact ⟨hhe.invFun x⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn ⊢
    rcases hn with rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl
