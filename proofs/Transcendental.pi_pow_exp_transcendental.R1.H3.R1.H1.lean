import OMAReductions.R_Transcendental_pi_pow_exp_transcendental_R1_H3_R1

-- Step Transcendental.pi_pow_exp_transcendental.R1.H3.R1.H1
-- Credit: @yidakra

open IntermediateField

lemma OMA.mem_alg {K : IntermediateField ℚ ℂ} {x : ℂ} (h : x ∈ K) : IsAlgebraic K x :=
  isAlgebraic_algebraMap (⟨x, h⟩ : K)

lemma OMA.trdeg_alg {K : IntermediateField ℚ ℂ} {S : Set ℂ}
    (hKL : K ≤ adjoin ℚ S) (halg : ∀ s ∈ S, IsAlgebraic K s) :
    Algebra.trdeg ℚ (adjoin ℚ S) = Algebra.trdeg ℚ K := by
  have h : K.toSubalgebra ≤ (adjoin ℚ S).toSubalgebra := hKL
  let _ : Algebra K (adjoin ℚ S) := (Subalgebra.inclusion h).toAlgebra
  have _ : IsScalarTower ℚ K (adjoin ℚ S) := Subalgebra.inclusion.isScalarTower_left h _
  have _ : FaithfulSMul K (adjoin ℚ S) := Subalgebra.inclusion.faithfulSMul h
  have _ : Algebra.IsAlgebraic K (adjoin ℚ S) := ⟨fun x => (isAlgebraic_algHom_iff
    ({ (adjoin ℚ S).val.toRingHom with commutes' := fun _ => rfl } : adjoin ℚ S →ₐ[K] ℂ)
    Subtype.val_injective).1 (mem_algebraicClosure_iff.1 ((adjoin_le_iff.2 fun s hs =>
      mem_algebraicClosure_iff.2 (halg s hs) :
      adjoin ℚ S ≤ (algebraicClosure K ℂ).restrictScalars ℚ) x.2))⟩
  rw [← trdeg_add_eq ℚ K (A := adjoin ℚ S), trdeg_eq_zero (R := K), add_zero]

theorem OMA.solution : OMA.R_Transcendental_pi_pow_exp_transcendental_R1_H3_R1.H1 := by
  refine ⟨fun z h => OMA.trdeg_alg (adjoin.mono _ _ _ Set.subset_union_right) ?_,
    fun z hz => ⟨hz.ne_zero, hz.injective, fun m hm =>
      ⟨?_, (OMA.trdeg_alg (adjoin_le_iff.2 ?_) ?_).symm⟩⟩⟩
  · rintro s (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (h i).tower_top _
    · exact OMA.mem_alg (subset_adjoin ℚ _ ⟨i, rfl⟩)
  · convert hz.units_smul fun _ => Units.mk0 (m : ℚ) (by positivity) using 1
    ext; simp [Rat.smul_def]
  · rintro s (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact mul_mem (_root_.natCast_mem _ m) (subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩))
    · rw [Function.comp_apply, Complex.exp_nat_mul, SetLike.mem_coe]
      exact pow_mem (by exact subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩)) m
  · rintro s (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · rw [← mul_div_cancel_left₀ (z i) (Nat.cast_ne_zero.2 hm.ne' : (m : ℂ) ≠ 0)]
      exact OMA.mem_alg (div_mem (subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)) (_root_.natCast_mem _ m))
    · refine IsAlgebraic.of_pow hm ?_
      rw [Function.comp_apply, ← Complex.exp_nat_mul]
      exact OMA.mem_alg (subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩))
