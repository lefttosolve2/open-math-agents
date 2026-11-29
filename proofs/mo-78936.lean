import OMAStatements.S_mo_78936

/-!
# Proof of mo-78936

For each Gaussian component `μ a = multivariateGaussian (m a) (S a)`, `IsGaussian.memLp_id`
gives `L^2` integrability of coordinate projections `x ↦ x i`, hence `L^1` integrability of
`x ↦ x i` and `x ↦ x i * x j`. By `integral_id_multivariateGaussian` and
`covariance_eval_multivariateGaussian`, each component has coordinate mean `m a i` and second
moment `S a i j + m a i * m a j`. Linearity of the Bochner integral over the weighted sum of
measures `ν = ∑ a, w a • μ a` (`integral_finsetSum_measure`, `integral_smul_nnreal_measure`)
immediately yields the mixture mean and covariance identities.
-/

namespace OMA.S_mo_78936.Proof

open MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem mo_78936_main :
    ∀ (k d : ℕ) (w : Fin k → ℝ≥0), ∑ a, w a = 1 →
    ∀ (m : Fin k → EuclideanSpace ℝ (Fin d)) (S : Fin k → Matrix (Fin d) (Fin d) ℝ),
    (∀ a, (S a).PosSemidef) →
    let ν := ∑ a, w a • multivariateGaussian (m a) (S a)
    let b := fun i => ∑ a, (w a : ℝ) * m a i
    (∀ i, (∫ x, x i ∂ν) = b i) ∧
    ∀ i j, (∫ x, x i * x j ∂ν) - (∫ x, x i ∂ν) * (∫ x, x j ∂ν) =
      (∑ a, (w a : ℝ) * (S a i j + m a i * m a j)) - b i * b j := by
  intro k d w _ m S hS
  dsimp only
  let μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)) := fun a => multivariateGaussian (m a) (S a)
  have hmem2_id : ∀ a : Fin k, MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 (μ a) :=
    fun a => IsGaussian.memLp_id (μ a) 2 (by norm_num)
  have hint_id : ∀ a : Fin k, Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (μ a) :=
    fun a => (hmem2_id a).integrable one_le_two
  have hmem2_coord : ∀ (a : Fin k) (i : Fin d), MemLp (fun x : EuclideanSpace ℝ (Fin d) => x i) 2 (μ a) :=
    fun a i => (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hmem2_id a)
  have hint_coord : ∀ (a : Fin k) (i : Fin d), Integrable (fun x : EuclideanSpace ℝ (Fin d) => x i) (μ a) :=
    fun a i => (hmem2_coord a i).integrable one_le_two
  have hint_mul : ∀ (a : Fin k) (i j : Fin d),
      Integrable (fun x : EuclideanSpace ℝ (Fin d) => x i * x j) (μ a) :=
    fun a i j => (hmem2_coord a i).integrable_mul (hmem2_coord a j)
  have hmean_comp : ∀ (a : Fin k) (i : Fin d), (∫ x, x i ∂μ a) = m a i := by
    intro a i
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hint_id a)
    simpa [μ, integral_id_multivariateGaussian] using h
  have hsec_comp : ∀ (a : Fin k) (i j : Fin d), (∫ x, x i * x j ∂μ a) = S a i j + m a i * m a j := by
    intro a i j
    have hcov := covariance_eval_multivariateGaussian (μ := m a) (hS a) i j
    rw [covariance_eq_sub (hmem2_coord a i) (hmem2_coord a j)] at hcov
    change (∫ x, x i * x j ∂μ a) - (∫ x, x i ∂μ a) * (∫ x, x j ∂μ a) = S a i j at hcov
    rw [hmean_comp a i, hmean_comp a j] at hcov
    linarith
  have hmean : ∀ i : Fin d, (∫ x, x i ∂∑ a, w a • μ a) = ∑ a, (w a : ℝ) * m a i := by
    intro i
    rw [integral_finsetSum_measure (fun a _ =>
      show Integrable _ (w a • μ a) from (hint_coord a i).smul_measure ENNReal.coe_ne_top)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [integral_smul_nnreal_measure, hmean_comp a i, NNReal.smul_def, smul_eq_mul]
  refine ⟨hmean, ?_⟩
  intro i j
  rw [hmean i, hmean j]
  have hsec : (∫ x, x i * x j ∂∑ a, w a • μ a) =
      ∑ a, (w a : ℝ) * (S a i j + m a i * m a j) := by
    rw [integral_finsetSum_measure (fun a _ =>
      show Integrable _ (w a • μ a) from (hint_mul a i j).smul_measure ENNReal.coe_ne_top)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [integral_smul_nnreal_measure, hsec_comp a i j, NNReal.smul_def, smul_eq_mul]
  rw [hsec]

end OMA.S_mo_78936.Proof

theorem OMA.solution : type_of% @OMA.S_mo_78936.main :=
  OMA.S_mo_78936.Proof.mo_78936_main
