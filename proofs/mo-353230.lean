import OMAStatements.S_mo_353230
import Mathlib

/-!
# Disproof of MathOverflow 353230

The question states a perturbation bound for normal matrices and applies it to `A + S`
where `A` is symmetric and `S` is skew-symmetric. However, `A + S` need not be normal when
`A` and `S` do not commute.

Take `n = 3`, `A = diag(0, -5, -5)`, `ν = 0`, and
`S = !![0, 2, 2; -2, 0, 1; -2, -1, 0]`.
Then `A` is symmetric with largest eigenvalue `ν = 0`, `Sᵀ = -S`, and
`9 * ‖x‖² - ‖S x‖² = (x₀ - 2 x₁ + 2 x₂)² ≥ 0`, so `specNorm S ≤ 3`.
Meanwhile `det(μ I - (A + S)) = (μ + 4) * (μ² + 6 μ + 10)`, whose roots are
`μ = -4` (with `|0 - μ| = 4 > 3`) and `μ = -3 ± i` (with `|0 - μ| = √10 > 3`).
Hence no complex eigenvalue `μ` of `A + S` satisfies `‖(0 : ℂ) - μ‖ ≤ specNorm S`.
-/

namespace OMA.Mo353230

open Matrix

noncomputable def A0 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, -5, 0; 0, 0, -5]

noncomputable def S0 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 2, 2; -2, 0, 1; -2, -1, 0]

lemma A0_isSymm : A0.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A0]

lemma S0_skew : S0ᵀ = -S0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [S0]

lemma A0_eig_zero : OMA.S_mo_353230.IsRealEigenvalue A0 0 := by
  refine ⟨![1, 0, 0], ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · ext i
    fin_cases i <;> simp [A0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma A0_eig_le_zero : ∀ ν' : ℝ, OMA.S_mo_353230.IsRealEigenvalue A0 ν' → ν' ≤ 0 := by
  rintro ν' ⟨v, hv, hAv⟩
  have hex : ∃ i : Fin 3, v i ≠ 0 := Function.ne_iff.mp hv
  obtain ⟨i, hi⟩ := hex
  have hrow := congrFun hAv i
  fin_cases i
  · simp [A0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hrow
    rcases hrow with hν | hv0
    · linarith
    · exact absurd hv0 hi
  · change v 1 ≠ 0 at hi
    simp [A0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hrow
    have h0 : (ν' + 5) * v 1 = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h5 | hv1
    · linarith
    · exact absurd hv1 hi
  · change v 2 ≠ 0 at hi
    simp [A0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hrow
    have h0 : (ν' + 5) * v 2 = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h5 | hv2
    · linarith
    · exact absurd hv2 hi

lemma specNorm_S0_le_three : OMA.S_mo_353230.specNorm S0 ≤ 3 := by
  unfold OMA.S_mo_353230.specNorm
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have hnorm_y : ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) S0 x‖ ^ 2 =
      (2 * x 1 + 2 * x 2) ^ 2 + (-2 * x 0 + x 2) ^ 2 + (-2 * x 0 - x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Matrix.toEuclideanCLM, Matrix.toLin_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, S0, Matrix.mulVec, dotProduct]
    ring
  have hnorm_x : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) S0 x‖ ^ 2 ≤ (3 * ‖x‖) ^ 2 := by
    rw [hnorm_y, mul_pow, hnorm_x]
    nlinarith [sq_nonneg (x 0 - 2 * x 1 + 2 * x 2)]
  have hy_nonneg : 0 ≤ ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) S0 x‖ := norm_nonneg _
  have hx_nonneg : 0 ≤ 3 * ‖x‖ := mul_nonneg (by norm_num) (norm_nonneg _)
  nlinarith

lemma det_char_eq (μ : ℂ) :
    (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (A0 + S0).map Complex.ofReal).det =
      (μ + 4) * (μ ^ 2 + 6 * μ + 10) := by
  simp [Matrix.det_fin_three, A0, S0]
  ring

lemma no_close_eig (μ : ℂ)
    (hμ : OMA.S_mo_353230.IsComplexEigenvalue (A0 + S0) μ)
    (hle : ‖(0 : ℂ) - μ‖ ≤ OMA.S_mo_353230.specNorm S0) : False := by
  obtain ⟨v, hv, hMv⟩ := hμ
  have hzero : (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (A0 + S0).map Complex.ofReal) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMv, sub_self]
  have hdet : (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (A0 + S0).map Complex.ofReal).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hzero⟩
  rw [det_char_eq] at hdet
  have hμ3 : ‖μ‖ ≤ 3 := by
    have h1 : ‖μ‖ = ‖(0 : ℂ) - μ‖ := by simp
    exact h1 ▸ hle.trans specNorm_S0_le_three
  rcases mul_eq_zero.mp hdet with hlin | hquad
  · have hμ4 : μ = -4 := eq_neg_of_add_eq_zero_left hlin
    rw [hμ4] at hμ3
    norm_num at hμ3
  · have hre := congrArg Complex.re hquad
    have him := congrArg Complex.im hquad
    simp [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] at hre him
    have hnsq : μ.re ^ 2 + μ.im ^ 2 ≤ 9 := by
      have hsq : Complex.normSq μ = ‖μ‖ ^ 2 := Complex.normSq_eq_norm_sq μ
      rw [Complex.normSq_apply, ← sq, ← sq] at hsq
      nlinarith [norm_nonneg μ]
    have him_fac : (2 * μ.re + 6) * μ.im = 0 := by linarith
    rcases mul_eq_zero.mp him_fac with hre3 | him0
    · nlinarith
    · nlinarith

end OMA.Mo353230

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353230.main) := by
  intro hmain
  obtain ⟨μ, hμ, _, hle⟩ :=
    hmain 3 OMA.Mo353230.A0 OMA.Mo353230.S0 0
      OMA.Mo353230.A0_isSymm OMA.Mo353230.S0_skew
      OMA.Mo353230.A0_eig_zero OMA.Mo353230.A0_eig_le_zero
  exact OMA.Mo353230.no_close_eig μ hμ hle
