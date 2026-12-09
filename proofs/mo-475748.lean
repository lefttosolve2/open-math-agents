import OMAStatements.S_mo_475748
import Mathlib

/-!
For a single scalar observation the weighted Gram norm is the fourth power
of the observation. Scaling the variance makes the proposed event lie in
any prescribed neighborhood of zero. The standard Gaussian has no atom there.
-/

open Matrix MeasureTheory ProbabilityTheory OMA.S_mo_475748 in
open scoped NNReal Matrix.Norms.L2Operator in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475748.main) := by
  rintro ⟨⟨C, p, hC, hp, hall⟩, _⟩
  let μ := gaussianReal 0 1
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have hsmall : μ ({0} : Set ℝ) < ENNReal.ofReal p := by
    rw [measure_singleton]
    exact ENNReal.ofReal_pos.mpr hp
  obtain ⟨U, hsub, hU, hmeasure⟩ := Set.exists_isOpen_lt_of_lt _ _ hsmall
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 (hsub (Set.mem_singleton 0))
  let t := (C + 1) / r ^ 4
  have ht : 0 < t := by dsimp [t]; positivity
  have hscale : t * r ^ 4 = C + 1 := div_mul_cancel₀ _ (by positivity)
  let v : Fin 1 → ℝ≥0 := fun _ => ⟨t, ht.le⟩
  have hvar (i : Fin 1) : (v i : ℝ) = t := rfl
  have hb := hall 0 0 v (fun _ _ _ => le_rfl)
  let ev := (fun z : Fin 1 × Fin 1 → ℝ => z (0, 0))
  have heval : MeasurePreserving ev (standard 1 1) μ :=
    measurePreserving_eval _ _
  apply hmeasure.not_ge
  refine hb.trans ((measure_mono ?_).trans (heval.measure_preimage hU.measurableSet.nullMeasurableSet).le)
  intro z hz
  change ev z ∈ U
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  by_contra! h
  have hfour : r ^ 4 ≤ (ev z) ^ 4 := calc
    r ^ 4 ≤ |ev z| ^ 4 := pow_le_pow_left₀ hr.le h _
    _ = (ev z) ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have heq : weightedGram (samples v z) =
      (Real.sqrt t * ev z) ^ 4 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [weightedGram, samples, hvar, ev, Matrix.vecMulVec]
    ring
  simp only [Set.mem_ofPred_eq, Nat.cast_zero, zero_add, mul_one, hvar] at hz
  rw [heq, norm_smul, norm_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hz
  have hs : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
  have hpow : (Real.sqrt t * ev z) ^ 4 = (t * (ev z) ^ 4) * t := by
    rw [mul_pow, show (Real.sqrt t) ^ 4 = ((Real.sqrt t) ^ 2) ^ 2 by ring, hs]
    ring
  rw [hpow] at hz
  have hupper : t * (ev z) ^ 4 ≤ C := by
    apply (mul_le_mul_iff_left₀ ht).mp
    linarith
  linarith [mul_le_mul_of_nonneg_left hfour ht.le]
