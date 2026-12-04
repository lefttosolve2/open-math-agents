import OMAStatements.S_mo_272682

namespace OMA.P_mo_272682

open OMA.S_mo_272682
open MeasureTheory ProbabilityTheory Set

theorem solution :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (B : Fin m → ℝ → Ω → ℝ) (w : Fin m → ℝ → ℝ)
    (_ : ∀ i t, Measurable (B i t))
    (_ : ∀ i t, t ∈ Icc (0 : ℝ) 1 →
      P.map (B i t) = gaussianReal 0 (Real.toNNReal (t * (1 - t))))
    (s t : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) (_ : t ∈ Icc (0 : ℝ) 1),
    (let X (r : ℝ) (ω : Ω) := ∑ i, w i r * B i r ω
     (∫ ω, X s ω ∂P) = 0 ∧
      covariance (X s) (X t) P =
        ∑ i, ∑ j, w i s * w j t * covariance (B i s) (B j t) P ∧
      (iIndepFun (fun i ω => (B i s ω, B i t ω)) P →
        (∀ i, covariance (B i s) (B i t) P = min s t - s * t) →
        covariance (X s) (X t) P = (min s t - s * t) * ∑ i, w i s * w i t)) := by
  intro Ω _ P _ m B w hmeas hmarg s t hs ht
  have hmem2 : ∀ i r, r ∈ Icc (0 : ℝ) 1 → MemLp (B i r) 2 P := by
    intro i r hr
    have h1 : MemLp (id : ℝ → ℝ) 2 (P.map (B i r)) := by
      rw [hmarg i r hr]
      exact memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff h1.aestronglyMeasurable (hmeas i r).aemeasurable).mp h1
  have hint : ∀ i r, r ∈ Icc (0 : ℝ) 1 → Integrable (B i r) P :=
    fun i r hr => (hmem2 i r hr).integrable one_le_two
  have hmean : ∀ i r, r ∈ Icc (0 : ℝ) 1 → ∫ ω, B i r ω ∂P = 0 := by
    intro i r hr
    have h1 := integral_map (hmeas i r).aemeasurable
      (aestronglyMeasurable_id (μ := P.map (B i r)))
    dsimp only [id] at h1
    rw [hmarg i r hr, integral_id_gaussianReal] at h1
    exact h1.symm
  have hmeanX : ∀ r, r ∈ Icc (0 : ℝ) 1 → ∫ ω, (∑ i, w i r * B i r ω) ∂P = 0 := by
    intro r hr
    rw [integral_finsetSum _ (fun i _ => (hint i r hr).const_mul (w i r))]
    simp [integral_const_mul, hmean _ r hr]
  have hcov_zero_mean : ∀ (f g : Ω → ℝ), (∫ ω, f ω ∂P = 0) → (∫ ω, g ω ∂P = 0) →
      covariance f g P = ∫ ω, f ω * g ω ∂P := by
    intro f g hf hg
    simp [covariance, hf, hg]
  have hcov_eq : covariance (fun ω => ∑ i, w i s * B i s ω) (fun ω => ∑ i, w i t * B i t ω) P =
      ∑ i, ∑ j, w i s * w j t * covariance (B i s) (B j t) P := by
    rw [hcov_zero_mean _ _ (hmeanX s hs) (hmeanX t ht)]
    have hexp : ∀ ω, (∑ i, w i s * B i s ω) * (∑ j, w j t * B j t ω) =
        ∑ i, ∑ j, w i s * w j t * (B i s ω * B j t ω) := by
      intro ω
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [hexp]
    have hint_prod : ∀ i j, Integrable (fun ω => B i s ω * B j t ω) P :=
      fun i j => (hmem2 i s hs).integrable_mul (hmem2 j t ht)
    rw [integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => (hint_prod i j).const_mul _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => (hint_prod i j).const_mul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hcov_zero_mean _ _ (hmean i s hs) (hmean j t ht)]
  refine ⟨hmeanX s hs, hcov_eq, ?_⟩
  intro hindep hcov_diag
  rw [hcov_eq]
  have hcross : ∀ i j : Fin m, i ≠ j → covariance (B i s) (B j t) P = 0 := by
    intro i j hij
    have hind_ij : IndepFun (B i s) (B j t) P :=
      (hindep.indepFun hij).comp measurable_fst measurable_snd
    rw [hcov_zero_mean _ _ (hmean i s hs) (hmean j t ht)]
    change ∫ ω, (B i s * B j t) ω ∂P = 0
    rw [hind_ij.integral_mul_eq_mul_integral (hmeas i s).aestronglyMeasurable
      (hmeas j t).aestronglyMeasurable, hmean i s hs, zero_mul]
  have hsum : ∑ i : Fin m, ∑ j : Fin m, w i s * w j t * covariance (B i s) (B j t) P =
      ∑ i : Fin m, w i s * w i t * (min s t - s * t) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [hcov_diag i]
    · intro j _ hji
      rw [hcross i j hji.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, ← Finset.sum_mul, mul_comm]

end OMA.P_mo_272682

theorem OMA.solution : type_of% @OMA.S_mo_272682.main := OMA.P_mo_272682.solution
