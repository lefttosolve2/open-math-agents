import OMAStatements.S_mo_475748

/-!
# Counterexample to uniform linear-in-variance bound for fourth-order Gaussian matrices (MO 475748)

We refute the main statement in the `1 × 1` case (`n = 0, k = 0`, corresponding to sample size `1`
and dimension `1`). Taking constant variance `v := fun _ => c`, each sample has value
`√c * z (0, 0)`, so the weighted fourth-order Gram matrix has single entry `c² * (z (0, 0))⁴`,
whereas the right-hand side of `boundAt 0 0 C p` is linear in `c` (`C * c`). For any `C > 0`
and `p > 0`, choosing `δ := min 1 (p / 4)` and `c := (C + 1) / δ⁴` forces the event
`‖weightedGram (samples v z)‖ ≤ C * c` to imply `|z (0, 0)| ≤ δ`. Since the standard Gaussian
density is bounded above by `1`, this event has probability at most `2 * δ < p`, contradicting
`boundAt 0 0 C p`.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Matrix.Norms.L2Operator

namespace OMA.P_mo_475748

private lemma gaussianReal_Icc_le (δ : ℝ) :
    gaussianReal 0 1 (Set.Icc (-δ) δ) ≤ ENNReal.ofReal (2 * δ) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Icc]
  have hle : ∀ x : ℝ, gaussianPDF 0 1 x ≤ 1 := by
    intro x
    rw [gaussianPDF_def]
    refine ENNReal.ofReal_le_one.mpr ?_
    unfold gaussianPDFReal
    have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := by
      refine Real.one_le_sqrt.mpr ?_
      have := Real.pi_gt_three
      simp only [NNReal.coe_one, mul_one]
      linarith
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      simp only [NNReal.coe_one, mul_one, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
    have hinv : (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hsqrt
    exact mul_le_one₀ hinv (Real.exp_nonneg _) hexp
  calc
    ∫⁻ x in Set.Icc (-δ) δ, gaussianPDF 0 1 x
        ≤ ∫⁻ _ in Set.Icc (-δ) δ, (1 : ENNReal) :=
          setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall fun x _ => hle x)
    _ = volume (Set.Icc (-δ) δ) := by simp
    _ = ENNReal.ofReal (2 * δ) := by
          rw [Real.volume_Icc]
          congr 1
          ring

private lemma abs_entry_le_l2_opNorm (M : Matrix (Fin 1) (Fin 1) ℝ) : |M 0 0| ≤ ‖M‖ := by
  let e : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => 1)
  have he : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e]
  have hle : ‖Matrix.toEuclideanLin M e‖ ≤ ‖M‖ * ‖e‖ := by
    exact (Matrix.toEuclideanLin M).toContinuousLinearMap.le_opNorm e
  rw [he, mul_one] at hle
  have hnorm : ‖Matrix.toEuclideanLin M e‖ = |M 0 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [e, Matrix.mulVec, dotProduct, Real.sqrt_sq_eq_abs]
  linarith

end OMA.P_mo_475748

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475748.main) := by
  rintro ⟨⟨C, p, hC, hp, hbound⟩, _⟩
  have h00 := hbound 0 0
  let δ : ℝ := min 1 (p / 4)
  have hδ_pos : 0 < δ := lt_min one_pos (by linarith)
  let c : ℝ≥0 := ⟨(C + 1) / δ ^ 4, div_nonneg (by linarith) (pow_nonneg hδ_pos.le 4)⟩
  let v : Fin 1 → ℝ≥0 := fun _ => c
  have hv : Antitone v := fun _ _ _ => le_rfl
  have hc_pos : 0 < (c : ℝ) := div_pos (by linarith) (pow_pos hδ_pos 4)
  have hprob := h00 v hv
  have hsub : {z : Fin 1 × Fin 1 → ℝ |
      ‖OMA.S_mo_475748.weightedGram (OMA.S_mo_475748.samples v z)‖ ≤
        C * (((0 : ℕ) : ℝ) + 1) * (v 0 : ℝ)} ⊆
      Set.univ.pi (fun _ : Fin 1 × Fin 1 => Set.Icc (-δ) δ) := by
    intro z hz p_idx _
    rcases p_idx with ⟨i, j⟩
    fin_cases i
    fin_cases j
    have hM00 :
        OMA.S_mo_475748.weightedGram (OMA.S_mo_475748.samples v z) 0 0 =
          (c : ℝ) ^ 2 * z (0, 0) ^ 4 := by
      unfold OMA.S_mo_475748.weightedGram OMA.S_mo_475748.samples
      simp [v, Matrix.vecMulVec_apply]
      calc
        (Real.sqrt (c : ℝ) * z (0, 0)) ^ 2 *
            (Real.sqrt (c : ℝ) * z (0, 0) * (Real.sqrt (c : ℝ) * z (0, 0)))
            = (Real.sqrt (c : ℝ) * Real.sqrt (c : ℝ)) ^ 2 * z (0, 0) ^ 4 := by ring
        _ = (c : ℝ) ^ 2 * z (0, 0) ^ 4 := by
            rw [Real.mul_self_sqrt (NNReal.coe_nonneg c)]
    have hnorm := OMA.P_mo_475748.abs_entry_le_l2_opNorm
      (OMA.S_mo_475748.weightedGram (OMA.S_mo_475748.samples v z))
    rw [hM00, abs_of_nonneg (by positivity)] at hnorm
    have hle : (c : ℝ) ^ 2 * z (0, 0) ^ 4 ≤ C * (c : ℝ) := by
      have hz' : ‖OMA.S_mo_475748.weightedGram (OMA.S_mo_475748.samples v z)‖ ≤ C * (c : ℝ) := by
        simpa [v] using hz
      exact hnorm.trans hz'
    have hz4 : z (0, 0) ^ 4 < δ ^ 4 := by
      have h1 : (c : ℝ) * z (0, 0) ^ 4 ≤ C := by
        nlinarith [hc_pos]
      have h2 : (c : ℝ) * δ ^ 4 = C + 1 := by
        change ((C + 1) / δ ^ 4) * δ ^ 4 = C + 1
        field_simp [hδ_pos.ne']
      nlinarith [hc_pos]
    have habs : |z (0, 0)| ≤ δ := by
      have hsq : (z (0, 0) ^ 2) ^ 2 < (δ ^ 2) ^ 2 := by linarith [show z (0, 0) ^ 4 = (z (0, 0) ^ 2) ^ 2 by ring, show δ ^ 4 = (δ ^ 2) ^ 2 by ring]
      have h2 : z (0, 0) ^ 2 < δ ^ 2 := by nlinarith [sq_nonneg (z (0, 0)), sq_nonneg δ]
      rw [← sq_abs (z (0, 0))] at h2
      have hlt : |z (0, 0)| < δ := by nlinarith [abs_nonneg (z (0, 0)), hδ_pos]
      exact hlt.le
    exact Set.mem_Icc.mpr (abs_le.mp habs)
  have hmeas : OMA.S_mo_475748.standard 1 1
      (Set.univ.pi (fun _ : Fin 1 × Fin 1 => Set.Icc (-δ) δ)) ≤ ENNReal.ofReal (2 * δ) := by
    unfold OMA.S_mo_475748.standard
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin, mul_one, pow_one]
    exact OMA.P_mo_475748.gaussianReal_Icc_le δ
  have hmono := measure_mono (μ := OMA.S_mo_475748.standard (0 + 1) (0 + 1)) hsub
  have hchain : ENNReal.ofReal p ≤ ENNReal.ofReal (2 * δ) :=
    hprob.trans (hmono.trans hmeas)
  have hreal : p ≤ 2 * δ := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
  have hδ_bound : 2 * δ ≤ p / 2 := by
    have : δ ≤ p / 4 := min_le_right 1 (p / 4)
    linarith
  linarith
