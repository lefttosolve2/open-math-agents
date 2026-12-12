import OMAReductions.R_Transcendental_pi_pow_exp_transcendental_R1_H1_R1
-- Credit: @Oceanswave

/-!
# Proof of `Transcendental.pi_pow_exp_transcendental.R1.H1.R1.H1`

We prove both halves of the `n = 2` Schanuel algebraic-dependence reduction:
1. If `z : Fin 2 → ℂ` is `ℚ`-linearly independent, then testing `Fintype.linearIndependent_iff`
   on `(1, 0)`, `(0, 1)`, and `(-q, 1)` yields `z 0 ≠ 0`, `z 1 ≠ 0`, and `z 1 ≠ (q : ℂ) * z 0`.
2. If either `z` or `Complex.exp ∘ z` has no nonzero annihilating polynomial in
   `MvPolynomial (Fin 2) ℚ`, then lifting that family into
   `K = IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))` via
   `AlgebraicIndependent.of_comp` yields `((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ K` by
   `AlgebraicIndependent.cardinalMk_le_trdeg` and `Cardinal.mk_fin 2`.
-/

theorem OMA.solution : OMA.R_Transcendental_pi_pow_exp_transcendental_R1_H1_R1.H1 := by
  intro z
  constructor
  · intro hlin
    have hli := Fintype.linearIndependent_iff.mp hlin
    refine ⟨?_, ?_, ?_⟩
    · intro hz0
      let g : Fin 2 → ℚ := fun i => if i = 0 then 1 else 0
      have hsum : ∑ i : Fin 2, g i • z i = 0 := by
        rw [Fin.sum_univ_two]
        change (1 : ℚ) • z 0 + (0 : ℚ) • z 1 = 0
        rw [hz0, smul_zero, zero_smul, add_zero]
      exact one_ne_zero (hli g hsum 0)
    · intro hz1
      let g : Fin 2 → ℚ := fun i => if i = 0 then 0 else 1
      have hsum : ∑ i : Fin 2, g i • z i = 0 := by
        rw [Fin.sum_univ_two]
        change (0 : ℚ) • z 0 + (1 : ℚ) • z 1 = 0
        rw [hz1, zero_smul, smul_zero, add_zero]
      exact one_ne_zero (hli g hsum 1)
    · intro q hq
      let g : Fin 2 → ℚ := fun i => if i = 0 then -q else 1
      have hsum : ∑ i : Fin 2, g i • z i = 0 := by
        rw [Fin.sum_univ_two]
        change (-q) • z 0 + (1 : ℚ) • z 1 = 0
        rw [Rat.smul_def, Rat.smul_def, hq]
        push_cast
        ring
      exact one_ne_zero (hli g hsum 1)
  · let K : IntermediateField ℚ ℂ :=
      IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))
    have hbound : ∀ w : Fin 2 → ℂ, (∀ i : Fin 2, w i ∈ K) →
        (∀ P : MvPolynomial (Fin 2) ℚ, MvPolynomial.aeval w P = 0 → P = 0) →
        ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ K := by
      intro w hw_mem hw_ind
      let w' : Fin 2 → K := fun i => ⟨w i, hw_mem i⟩
      have hw_ai : AlgebraicIndependent ℚ (K.val ∘ w') :=
        algebraicIndependent_iff.mpr hw_ind
      have hw'_ai : AlgebraicIndependent ℚ w' :=
        AlgebraicIndependent.of_comp K.val hw_ai
      have hle : Cardinal.mk (Fin 2) ≤ Algebra.trdeg ℚ K := hw'_ai.cardinalMk_le_trdeg
      rw [Cardinal.mk_fin 2] at hle
      exact hle
    rintro (hz_ind | hexp_ind)
    · exact hbound z (fun i => IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)) hz_ind
    · exact hbound (Complex.exp ∘ z)
        (fun i => IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩)) hexp_ind
