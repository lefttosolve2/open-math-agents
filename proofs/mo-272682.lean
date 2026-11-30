import OMAStatements.S_mo_272682

open MeasureTheory ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_272682.main := by
  intro Ω _ P _ m B w hmeas hmarg s t hs ht X
  have hLp (i : Fin m) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : MemLp (B i r) 2 P := by
    have h : HasGaussianLaw (B i r) P := ⟨by rw [hmarg i r hr]; infer_instance⟩
    exact h.memLp_two
  have hMean (i : Fin m) : (∫ ω, B i s ω ∂P) = 0 := by
    change (∫ ω, id (B i s ω) ∂P) = 0
    rw [← integral_map (hmeas i s).aemeasurable (aestronglyMeasurable_id), hmarg i s hs]
    exact integral_id_gaussianReal
  have hWeighted (i : Fin m) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      MemLp (fun ω => w i r * B i r ω) 2 P :=
    (hLp i r hr).const_smul (w i r)
  have hCov : covariance (X s) (X t) P =
      ∑ i, ∑ j, w i s * w j t * covariance (B i s) (B j t) P := by
    dsimp only [X]
    rw [covariance_fun_sum_fun_sum (fun i => hWeighted i s hs) (fun i => hWeighted i t ht)]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]
  refine ⟨?_, hCov, ?_⟩
  · dsimp only [X]
    rw [integral_finsetSum _ (fun i _ => (hWeighted i s hs).integrable (by norm_num))]
    simp [integral_const_mul, hMean]
  · intro hInd hBridge
    rw [hCov, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [hBridge]
      ring
    · intro j _ hji
      have hij : i ≠ j := Ne.symm hji
      have hPair := hInd.indepFun hij
      have hCross : IndepFun (B i s) (B j t) P :=
        hPair.comp measurable_fst measurable_snd
      rw [hCross.covariance_eq_zero (hLp i s hs) (hLp j t ht), mul_zero]
