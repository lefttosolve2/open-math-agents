import OMAStatements.S_mo_257283

namespace D8MatrixNorm
open OMA.S_mo_257283

lemma continuous_output {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Continuous (outputNorm A) := by
  unfold outputNorm Matrix.mulVec dotProduct
  fun_prop

lemma nonneg_output {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) : 0 ≤ outputNorm A x := by
  exact Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma scale_output {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (r : ℝ) :
    outputNorm A (r • x)=|r| * outputNorm A x := by
  simp only [outputNorm,WithLp.ofLp_smul,Matrix.mulVec_smul,Pi.smul_apply,
    norm_smul,Real.norm_eq_abs,Finset.mul_sum]

lemma zero_output {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    outputNorm A (0 : EuclideanSpace ℂ (Fin n))=0 := by
  simp [outputNorm]

lemma whole : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℂ) (b : ℝ),0 ≤ b →
    ∃ x₀ : EuclideanSpace ℂ (Fin n),‖x₀‖ ≤ b ∧
      outputNorm A '' {x | ‖x‖ ≤ b}=Set.Icc 0 (outputNorm A x₀) := by
  intro m n A b hb
  have hne : (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) b).Nonempty :=
    ⟨0,by simpa using hb⟩
  obtain ⟨x₀,hx₀,hm⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) b).exists_isMaxOn
    hne (continuous_output A).continuousOn
  have hx : ‖x₀‖ ≤ b := by simpa using hx₀
  refine ⟨x₀,hx,?_⟩
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨nonneg_output A x,hm (by simpa using hx)⟩
  · intro ht
    have hM := nonneg_output A x₀
    by_cases hzero : outputNorm A x₀=0
    · have htzero : t=0 := le_antisymm (ht.2.trans_eq hzero) ht.1
      exact ⟨0,by simpa using hb,by simpa [htzero] using zero_output A⟩
    · have hpos : 0 < outputNorm A x₀ := lt_of_le_of_ne hM (Ne.symm hzero)
      have hr0 : 0 ≤ t/outputNorm A x₀ := div_nonneg ht.1 hM
      have hr1 : t/outputNorm A x₀ ≤ 1 := (div_le_one hpos).2 ht.2
      refine ⟨(t/outputNorm A x₀) • x₀,?_,?_⟩
      · change ‖(t/outputNorm A x₀) • x₀‖ ≤ b
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr0]
        exact (mul_le_mul_of_nonneg_left hx hr0).trans
          ((mul_le_mul_of_nonneg_right hr1 hb).trans_eq (one_mul b))
      · rw [scale_output,abs_of_nonneg hr0,div_mul_cancel₀ _ hzero]

end D8MatrixNorm

theorem OMA.solution : type_of% @OMA.S_mo_257283.main := D8MatrixNorm.whole
