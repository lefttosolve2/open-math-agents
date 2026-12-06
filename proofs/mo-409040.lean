import OMAStatements.S_mo_409040
import Mathlib

/-!
# Range basis from row-echelon reduction (MathOverflow 409040)

Given `A : (Fin m → ℝ) →ₗ[ℝ] (Fin r → ℝ) × (Fin s → ℝ)` and a linear equivalence
`E` whose top block `x ↦ (E (A x)).1` is surjective while `x ↦ (E (A x)).2` vanishes,
we show `A.range = E₂.ker` where `E₂ = snd ∘ E`, and prove that `v i = E.symm (Pi.single i 1, 0)`
is a linearly independent spanning family for `A.range`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_409040.main := by
  intro m r s A E hsurj hzero E₂
  have hrange : A.range = E₂.ker := by
    ext y
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨x, rfl⟩
      exact hzero x
    · intro hy
      obtain ⟨x, hx⟩ := hsurj (E y).1
      refine ⟨x, E.injective (Prod.ext hx ?_)⟩
      change (E y).2 = 0 at hy
      rw [hzero x, hy]
  let v : Fin r → (Fin r → ℝ) × (Fin s → ℝ) := fun i => E.symm (Pi.single i 1, 0)
  refine ⟨hrange, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hE := congrArg E hc
    simp only [map_sum, map_smul, map_zero, LinearEquiv.apply_symm_apply] at hE
    have h1 := congrArg (fun p : (Fin r → ℝ) × (Fin s → ℝ) => p.1 i) hE
    simp only [Finset.sum_apply, Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Prod.fst_zero, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
    exact h1
  · rw [hrange]
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change (E (E.symm (Pi.single i (1 : ℝ), (0 : Fin s → ℝ)))).2 = 0
      simp
    · intro y hy
      rw [LinearMap.mem_ker] at hy
      change (E y).2 = 0 at hy
      have hy_prod : E y = ∑ i : Fin r, (E y).1 i • (Pi.single i (1 : ℝ), (0 : Fin s → ℝ)) := by
        refine Prod.ext ?_ ?_
        · ext j
          simp only [Finset.sum_apply, Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
        · rw [hy, Prod.snd_sum]
          simp
      have hy_eq : y = ∑ i : Fin r, (E y).1 i • E.symm (Pi.single i (1 : ℝ), (0 : Fin s → ℝ)) := by
        calc y = E.symm (E y) := (E.symm_apply_apply y).symm
          _ = E.symm (∑ i : Fin r, (E y).1 i • (Pi.single i (1 : ℝ), (0 : Fin s → ℝ))) :=
              congrArg E.symm hy_prod
          _ = ∑ i : Fin r, (E y).1 i • E.symm (Pi.single i (1 : ℝ), (0 : Fin s → ℝ)) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul]
      rw [hy_eq]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
