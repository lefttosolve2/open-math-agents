import OMAStatements.S_mo_272682

/-!
# Proof for MathOverflow 272682

Proves `OMA.S_mo_272682.main`: for any collection of random variables `B i r` with centered
Gaussian marginals on `[0, 1]`, any finite weighted sum `X r = ∑ i, w i r * B i r` has zero
mean, its covariance expands bilinearly into the cross-covariances, and under independence across
indices `i` the off-diagonal terms vanish.
-/

open MeasureTheory ProbabilityTheory Set

/-- Mean, covariance expansion, and independent-index simplification for weighted sums of
Gaussian-marginal processes. -/
theorem OMA.solution : type_of% @OMA.S_mo_272682.main := by
  intro Ω _ P _ m B w hmeas hmarg s t hs ht
  have hB_memLp : ∀ i r, r ∈ Icc (0 : ℝ) 1 → MemLp (B i r) 2 P := by
    intro i r hr
    have hmap : MemLp id 2 (P.map (B i r)) := by
      rw [hmarg i r hr]
      exact memLp_id_gaussianReal' 2 (by simp)
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hmeas i r).aemeasurable).mp hmap
  have hB_int : ∀ i r, r ∈ Icc (0 : ℝ) 1 → ∫ ω, B i r ω ∂P = 0 := by
    intro i r hr
    have h : ∫ ω, B i r ω ∂P = ∫ y : ℝ, y ∂(P.map (B i r)) :=
      (integral_map (hmeas i r).aemeasurable aestronglyMeasurable_id).symm
    rw [h, hmarg i r hr, integral_id_gaussianReal]
  have hmean : (∫ ω, ∑ i, w i s * B i s ω ∂P) = 0 := by
    rw [integral_finsetSum]
    · simp only [integral_const_mul, hB_int _ s hs, mul_zero, Finset.sum_const_zero]
    · intro i _
      exact ((hB_memLp i s hs).integrable one_le_two).const_mul (w i s)
  have hcov_expand :
      covariance (fun ω => ∑ i, w i s * B i s ω) (fun ω => ∑ i, w i t * B i t ω) P =
        ∑ i, ∑ j, w i s * w j t * covariance (B i s) (B j t) P := by
    rw [covariance_fun_sum_fun_sum (fun i => (hB_memLp i s hs).const_mul (w i s))
      (fun j => (hB_memLp j t ht).const_mul (w j t))]
    simp only [covariance_const_mul_left, covariance_const_mul_right]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨hmean, hcov_expand, ?_⟩
  intro hindep hcov_diag
  rw [hcov_expand]
  have h_off : ∀ i j : Fin m, i ≠ j → covariance (B i s) (B j t) P = 0 := by
    intro i j hij
    have hind_pair := hindep.indepFun hij
    have hind_ij : B i s ⟂ᵢ[P] B j t := hind_pair.comp measurable_fst measurable_snd
    exact hind_ij.covariance_eq_zero (hB_memLp i s hs) (hB_memLp j t ht)
  calc
    ∑ i, ∑ j, w i s * w j t * covariance (B i s) (B j t) P
        = ∑ i, w i s * w i t * covariance (B i s) (B i t) P := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · intro j _ hji
        rw [h_off i j hji.symm, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    _ = ∑ i, w i s * w i t * (min s t - s * t) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcov_diag i]
    _ = (min s t - s * t) * ∑ i, w i s * w i t := by
      rw [← Finset.sum_mul, mul_comm]
