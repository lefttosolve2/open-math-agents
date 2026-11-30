import OMAStatements.S_mo_270707

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem mean_uniform (D : ℕ) (hD : 0 < D) :
    ∫ x : Fin D, (x.val : ℝ) ∂(uniformOn Set.univ) = ((D : ℝ) - 1) / 2 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hu : (uniformOn Set.univ : Measure (Fin D)) =
      (D : ℝ≥0∞)⁻¹ • Measure.count := by
    ext s hs
    simp [uniformOn_univ, div_eq_mul_inv, mul_comm]
  rw [hu, integral_smul_measure, integral_count]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  have hsum : (∑ i : Fin D, (i.val : ℝ)) * 2 = (D : ℝ) * ((D : ℝ) - 1) := by
    rw [Fin.sum_univ_eq_sum_range]
    have hh := congrArg (fun x : ℕ => (x : ℝ)) (Finset.sum_range_id_mul_two D)
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat,
      Nat.cast_sub (show 1 ≤ D by omega), Nat.cast_one] using hh
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  rw [mul_assoc, hsum, ← mul_assoc, inv_mul_cancel₀ hD'.ne', one_mul]


set_option maxHeartbeats 1000000 in
private theorem concentration :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n D : ℕ), 0 < n → 0 < D →
      ∀ (X : Fin n → Ω → Fin D) (ε : ℝ), 0 ≤ ε →
        (∀ i, HasLaw (X i) (uniformOn Set.univ) P) →
        (∀ i j, i ≠ j → IndepFun (X i) (X j) P) →
        P {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε} ≤
          ENNReal.ofReal (16 * (ε + (D : ℝ)^2) / n) := by
  classical
  intro Ω _ P _ n D hn hD X ε hε hlaw hind
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  let f (i : Fin n) (ω : Ω) := ((X i ω).val : ℝ)
  let S : Ω → ℝ := ∑ i, f i
  have hm : Measurable (fun x : Fin D => (x.val : ℝ)) := measurable_of_finite _
  have hmeas (i : Fin n) : AEMeasurable (f i) P := hm.comp_aemeasurable (hlaw i).aemeasurable
  have hb (i : Fin n) (ω : Ω) : 0 ≤ f i ω ∧ f i ω ≤ (D : ℝ) :=
    ⟨Nat.cast_nonneg _, by
      change ((X i ω).val : ℝ) ≤ (D : ℝ)
      exact_mod_cast (X i ω).isLt.le⟩
  have hLp (i : Fin n) : MemLp (f i) 2 P :=
    MemLp.of_bound (hmeas i).aestronglyMeasurable D <| Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (hb i ω).1]
      exact (hb i ω).2
  have hmean (i : Fin n) : P[f i] = ((D : ℝ) - 1) / 2 := by
    exact ((hlaw i).integral_comp hm.aestronglyMeasurable).trans (mean_uniform D hD)
  have hmeanS : P[S] = (n : ℝ) * (((D : ℝ) - 1) / 2) := by
    unfold S
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum]
    · simp [hmean, nsmul_eq_mul]
    · exact fun i _ => (hLp i).integrable (by norm_num)
  have hvar (i : Fin n) : variance (f i) P ≤ (D : ℝ)^2 := by
    rw [variance_eq_sub (hLp i)]
    apply (sub_le_self _ (sq_nonneg _)).trans
    calc
      _ ≤ ∫ _ : Ω, (D : ℝ)^2 ∂P := by
        apply integral_mono_ae (hLp i).integrable_sq (integrable_const _)
        filter_upwards with x
        exact pow_le_pow_left₀ (hb i x).1 (hb i x).2 2
      _ = _ := by simp
  have hvarS : variance S P ≤ (n : ℝ) * (D : ℝ)^2 := by
    unfold S
    rw [IndepFun.variance_sum (fun i _ => hLp i) (fun i _ j _ hij => (hind i j hij).comp hm hm)]
    exact (Finset.sum_le_sum (fun i _ => hvar i)).trans_eq (by simp [nsmul_eq_mul])
  have hS : MemLp S 2 P := by
    rw [show S = (fun ω => ∑ i, f i ω) from funext (by simp [S, Finset.sum_apply])]
    exact memLp_finsetSum Finset.univ (fun i _ => hLp i)
  have hSapp (ω : Ω) : S ω = ∑ i, ((X i ω).val : ℝ) := by
    simp only [S, Finset.sum_apply, f]
  simp_rw [← hSapp]

  change P {ω | |S ω - (n : ℝ) * D / 2| ≤ ε} ≤ _
  by_cases he : (n : ℝ) / 4 ≤ ε
  · apply (prob_le_one (μ := P)).trans
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ hn']
    nlinarith [sq_nonneg (D : ℝ)]
  · have hset : {ω | |S ω - (n : ℝ) * D / 2| ≤ ε} ⊆
        {ω | (n : ℝ) / 4 ≤ |S ω - P[S]|} := by
      intro ω hω
      change |S ω - (n : ℝ) * D / 2| ≤ ε at hω
      change (n : ℝ) / 4 ≤ |S ω - P[S]|
      have hl := (abs_le.mp hω).1
      rw [hmeanS]
      apply le_trans _ (le_abs_self _)
      linarith
    apply (measure_mono hset).trans ((meas_ge_le_variance_div_sq hS (by positivity)).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ((n : ℝ) * (D : ℝ)^2) / ((n : ℝ) / 4)^2 :=
        div_le_div_of_nonneg_right hvarS (sq_nonneg _)
      _ = 16 * (D : ℝ)^2 / n := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hn'.le

theorem OMA.solution : type_of% @OMA.S_mo_270707.main := by
  refine ⟨concentration, ?_⟩
  intro n hn
  refine ⟨fun _ x => x, fun _ => ⟨aemeasurable_id, Measure.map_id⟩, ?_⟩
  have hset : {x : Fin 2 | (∑ _i : Fin n, (x.val : ℝ)) = (n : ℝ) * 2 / 2} = {1} := by
    ext x
    fin_cases x
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      simp only [Set.mem_ofPred_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Set.mem_singleton_iff]
      norm_num
      linarith
    · simp [nsmul_eq_mul]
  rw [hset, uniformOn_univ]
  norm_num
