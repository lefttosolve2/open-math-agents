import OMAStatements.S_mo_272682

open MeasureTheory ProbabilityTheory Set

namespace OMA.X_mo_272682

theorem X_main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (B : Fin m → ℝ → Ω → ℝ) (w : Fin m → ℝ → ℝ)
    (hmeas : ∀ i t, Measurable (B i t))
    (hmarg : ∀ i t, t ∈ Icc (0 : ℝ) 1 →
      P.map (B i t) = gaussianReal 0 (Real.toNNReal (t * (1 - t))))
    (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1),
    (let X (r : ℝ) (ω : Ω) := ∑ i, w i r * B i r ω
     (∫ ω, X s ω ∂P) = 0 ∧
      covariance (X s) (X t) P =
        ∑ i, ∑ j, w i s * w j t * covariance (B i s) (B j t) P ∧
      (iIndepFun (fun i ω => (B i s ω, B i t ω)) P →
        (∀ i, covariance (B i s) (B i t) P = min s t - s * t) →
        covariance (X s) (X t) P = (min s t - s * t) * ∑ i, w i s * w i t)) := by
  intro Ω _ P _ m B w hmeas hmarg s t hs ht
  have hL2 : ∀ i r, r ∈ Icc (0 : ℝ) 1 → MemLp (B i r) 2 P := by
    intro i r hr
    have h1 : MemLp id 2 (P.map (B i r)) := by
      rw [hmarg i r hr]; exact memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hmeas i r).aemeasurable).1 h1
  have hint0 : ∀ i r, r ∈ Icc (0 : ℝ) 1 → ∫ ω, B i r ω ∂P = 0 := by
    intro i r hr
    have h1 : ∫ x, x ∂(P.map (B i r)) = ∫ ω, B i r ω ∂P :=
      integral_map (hmeas i r).aemeasurable aestronglyMeasurable_id
    rw [← h1, hmarg i r hr, integral_id_gaussianReal]
  have hcov : covariance (fun ω ↦ ∑ i, w i s * B i s ω) (fun ω ↦ ∑ i, w i t * B i t ω) P =
      ∑ i, ∑ j, w i s * w j t * covariance (B i s) (B j t) P := by
    rw [covariance_fun_sum_fun_sum (X := fun i ω ↦ w i s * B i s ω)
      (Y := fun i ω ↦ w i t * B i t ω)
      (fun i ↦ (hL2 i s hs).const_mul _) (fun i ↦ (hL2 i t ht).const_mul _)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]
  refine ⟨?_, hcov, ?_⟩
  · show ∫ ω, ∑ i, w i s * B i s ω ∂P = 0
    rw [integral_finset_sum _ (fun i _ ↦ ((hL2 i s hs).integrable one_le_two).const_mul _)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, hint0 i s hs, mul_zero]
  · intro hind hdiag
    show covariance (fun ω ↦ ∑ i, w i s * B i s ω) (fun ω ↦ ∑ i, w i t * B i t ω) P = _
    rw [hcov, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [hdiag i]; ring
    · intro j _ hji
      have hij : IndepFun (fun ω ↦ (B i s ω, B i t ω)) (fun ω ↦ (B j s ω, B j t ω)) P :=
        hind.indepFun (Ne.symm hji)
      have h2 : IndepFun (B i s) (B j t) P := by
        have := hij.comp measurable_fst measurable_snd
        exact this
      rw [h2.covariance_eq_zero (hL2 i s hs) (hL2 j t ht), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h

end OMA.X_mo_272682

theorem OMA.solution : type_of% @OMA.S_mo_272682.main := OMA.X_mo_272682.X_main
