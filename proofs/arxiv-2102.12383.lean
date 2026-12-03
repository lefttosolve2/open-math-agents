import OMAStatements.S_arxiv_2102_12383
import Mathlib
theorem hq2aux_2102_smul {F : Type*} [Field F] {N D : ℕ} (P : MvPolynomial (Fin N) ℤ)
    (hP : P.IsHomogeneous D) (c : F) (α : Fin N → F) :
    MvPolynomial.aeval (c • α) P = c ^ D * MvPolynomial.aeval α P := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : ∑ i, d i = D := by
    have := hP (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem hq2aux_2102_leg {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (a : F) : OMA.S_arxiv_2102_12383.legendre F a = quadraticChar F a := by
  unfold OMA.S_arxiv_2102_12383.legendre
  have := quadraticChar_card_sqrts hF a
  rw [Set.toFinset_setOf] at this
  rw [this]
  ring

open OMA.S_arxiv_2102_12383 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_12383.main := by
  intro F _ _ _ hF N P D hP hD
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare hF
  have hc0 : c ≠ 0 := by rintro rfl; exact hc ⟨0, by simp⟩
  have hχc : quadraticChar F c = -1 := quadraticChar_neg_one_iff_not_isSquare.2 hc
  unfold legendreSum
  simp only [hq2aux_2102_leg hF]
  set S := ∑ α : Fin N → F, quadraticChar F (MvPolynomial.aeval α P) with hS
  have hshift : S = ∑ α : Fin N → F, quadraticChar F (MvPolynomial.aeval (c • α) P) := by
    rw [hS]
    exact (Fintype.sum_bijective (fun α : Fin N → F => c • α)
      ⟨fun x y h => smul_right_injective _ hc0 h, fun y => ⟨c⁻¹ • y, by simp [smul_smul, hc0]⟩⟩
      _ _ (fun _ => rfl)).symm
  have hneg : S = -S := by
    conv_lhs => rw [hshift]
    rw [hS, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro α _
    rw [hq2aux_2102_smul P hP c α, map_mul, map_pow, hχc, hD.neg_one_pow]
    ring
  linarith
