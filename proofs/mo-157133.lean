import OMAStatements.S_mo_157133

open scoped NNReal Topology

open MeasureTheory Filter OMA.S_mo_157133 in
set_option maxHeartbeats 1800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157133.main) := by
  intro h
  let V := Fin 2 → ℝ≥0
  let spike (n : ℕ) : V := fun i => if i = 1 then (n : ℝ≥0) + 1 else 0
  have zero_eval (i : Fin 2) : (0 : V) i = 0 := rfl
  let t (n : ℕ) := ((n : ℝ) + 1)⁻¹ ^ 3
  have ht0 (n : ℕ) : 0 ≤ t n := by dsimp [t]; positivity
  have ht1 (n : ℕ) : t n ≤ 1 := by
    have h' : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
      simpa using (inv_le_inv₀ (show 0 < (n : ℝ) + 1 by positivity) zero_lt_one).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact pow_le_one₀ (by positivity) h'
  let μ (n : ℕ) : Measure V :=
    ENNReal.ofReal (1 - t n) • Measure.dirac (0 : V) +
      ENNReal.ofReal (t n) • Measure.dirac (spike n)
  let Q (n : ℕ) : ProbabilityMeasure V := ⟨μ n, ⟨by
    simp only [μ, Measure.add_apply _ _ _, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (ht1 n)) (ht0 n)]
    simp⟩⟩
  let Qt : ProbabilityMeasure V := ⟨Measure.dirac (0 : V), inferInstance⟩
  have hdir (f : V → ℝ) (v : V) (a : ℝ) :
      Integrable f (ENNReal.ofReal a • Measure.dirac v) :=
    (integrable_dirac (a := v) (f := f) enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hmean (f : V → ℝ) (n : ℕ) :
      (∫ v, f v ∂(Q n : Measure V)) = (1 - t n) * f 0 + t n * f (spike n) := by
    change (∫ v, f v ∂μ n) = _
    dsimp only [μ]
    rw [integral_add_measure (hdir f 0 _) (hdir f (spike n) _)]
    simp [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal,
      sub_nonneg.mpr (ht1 n), ht0 n, smul_eq_mul]
  have hlim : Tendsto t atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
    simpa [t] using hnat.inv_tendsto_atTop.pow 3
  have hweak : Tendsto Q atTop (𝓝 Qt) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    change Tendsto (fun n => ∫ v, f v ∂(Q n : Measure V)) atTop
      (𝓝 (∫ v, f v ∂Measure.dirac (0 : V)))
    simp only [hmean, integral_dirac]
    have htail : Tendsto (fun n => t n * f (spike n)) atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun n => t n * ‖f‖)
      · intro n
        rw [norm_mul, Real.norm_of_nonneg (ht0 n)]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (ht0 n)
      · simpa using hlim.mul_const ‖f‖
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).mul_const (f 0)).add htail
  have hgrid (n : ℕ) (hn : 1 ≤ n) :
      (∀ᵐ v ∂(Q n : Measure V), ∀ i, v i ∈ gridU n) := by
    have hzero (i : Fin 2) : (0 : V) i ∈ gridU n := ⟨0, by change (0 : ℝ≥0) = (0 : ℕ) / n; simp⟩
    have hspike (i : Fin 2) : spike n i ∈ gridU n := by
      by_cases hi : i = 1
      · refine ⟨(n + 1) * n, ?_⟩
        simp [spike, hi, Nat.cast_mul, Nat.cast_add, show (n : ℝ≥0) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]
      · exact ⟨0, by simp [spike, hi]⟩
    have h₀ : ∀ᵐ v ∂Measure.dirac (0 : V), ∀ i : Fin 2, v i ∈ gridU n :=
      by simpa only [ae_dirac_eq, eventually_pure] using hzero
    have h₁ : ∀ᵐ v ∂Measure.dirac (spike n), ∀ i : Fin 2, v i ∈ gridU n :=
      by simpa only [ae_dirac_eq, eventually_pure] using hspike
    exact ae_add_measure_iff.mpr
      ⟨Measure.ae_smul_measure h₀ _, Measure.ae_smul_measure h₁ _⟩
  have htail (A : ℝ) (n : ℕ) :
      (∫ v : V, (if A < (v 0 : ℝ) then (v 0 : ℝ) else 0) ∂(Q n : Measure V)) = 0 := by
    rw [hmean]
    simp [spike, zero_eval]
  let g (x : ℝ≥0) : ℝ := (x : ℝ) ^ (3 : ℕ)
  have hmoment (n : ℕ) : (∫ v : V, g (v 1) ∂(Q n : Measure V)) = 1 := by
    rw [hmean]
    simp [g, spike, t, zero_eval, inv_pow, inv_mul_cancel₀ (show ((n : ℝ) + 1) ^ 3 ≠ 0 by positivity)]
  have hbound (x : ℝ≥0) : |g x| ≤ 1 * (1 + (x : ℝ) ^ (3 : ℝ)) := by
    rw [show (x : ℝ) ^ (3 : ℝ) = (x : ℝ) ^ (3 : ℕ) from Real.rpow_natCast _ 3, one_mul]
    dsimp [g]
    exact (abs_of_nonneg (by positivity : 0 ≤ (x : ℝ) ^ (3 : ℕ))).le.trans
      (le_add_of_nonneg_left zero_le_one)
  have hh := h 2 (by decide) 3 (by norm_num) Q Qt ?_ hweak ?_ ?_ g (by dsimp [g]; fun_prop)
    ⟨1, hbound⟩
  · have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
      convert hh using 1
      · funext n
        exact (hmoment n).symm
      · change 𝓝 (0 : ℝ) = 𝓝 (∫ v : V, g (v 1) ∂Measure.dirac (0 : V))
        simp [integral_dirac, g, zero_eval]
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst)
  · intro n hn
    refine ⟨hgrid n hn, ?_⟩
    change Integrable _ (μ n)
    exact (hdir _ 0 _).add_measure (hdir _ (spike n) _)
  · intro k hk ε hε
    have hk' : k = 0 := Fin.ext (by omega)
    subst k
    refine ⟨0, fun A _ n _ => ?_⟩
    rw [htail]
    exact hε.le
  · refine ⟨1, fun n _ => ?_⟩
    simp_rw [show ∀ x : ℝ, x ^ (3 : ℝ) = x ^ (3 : ℕ) from fun x => Real.rpow_natCast x 3]
    exact (hmoment n).le
