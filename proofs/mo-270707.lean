import OMAStatements.S_mo_270707

/-!
# Proof of pairwise-independent anti-concentration and counterexample (`mo-270707`)

We prove both conjuncts:
1. For pairwise independent random variables `X_i` distributed uniformly on
   `Fin D`, the sum `S = ∑ i, X_i` has expectation `n * (D - 1) / 2` and variance
   at most `n * D^2`. Chebyshev's inequality around the offset target `n * D / 2`
   gives the `O((ε + D^2) / n)` upper bound.
2. Taking all `X_i` equal to the identity on `(Fin 2, uniformOn univ)` gives
   uniform marginals whose sum equals `n = n * 2 / 2` with probability `1 / 2`.
-/

namespace OMA.P_mo_270707

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

private lemma sum_fin_val_real (D : ℕ) :
    (∑ k : Fin D, ((k : ℕ) : ℝ)) = (D : ℝ) * ((D : ℝ) - 1) / 2 := by
  have hnat : 2 * (∑ k : Fin D, (k : ℕ)) = D * (D - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k) D, Finset.sum_range_id]
    rcases Nat.even_mul_pred_self D with ⟨m, hm⟩
    omega
  have hreal : (2 : ℝ) * (∑ k : Fin D, ((k : ℕ) : ℝ)) = ((D * (D - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  cases D with
  | zero => simp
  | succ D' =>
    push_cast at hreal ⊢
    linarith

private lemma uniformOn_fin_singleton {D : ℕ} [NeZero D] (k : Fin D) :
    (uniformOn (Set.univ : Set (Fin D))) {k} = (D : ℝ≥0∞)⁻¹ := by
  rw [uniformOn, cond_apply MeasurableSet.univ, Set.univ_inter]
  simp [Measure.count_univ]

private lemma integral_uniformOn_fin {D : ℕ} [NeZero D] (f : Fin D → ℝ) :
    (∫ k : Fin D, f k ∂(uniformOn (Set.univ : Set (Fin D)))) =
      (D : ℝ)⁻¹ * ∑ k : Fin D, f k := by
  have : IsFiniteMeasure (uniformOn (Set.univ : Set (Fin D))) := by
    refine ⟨?_⟩
    rw [uniformOn, cond_apply MeasurableSet.univ, Set.univ_inter]
    simp [Measure.count_univ, ENat.card_eq_coe_fintype_card]
    have hD0 : (D : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
    have hDtop : (D : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top D
    rw [ENNReal.inv_mul_cancel hD0 hDtop]
    exact ENNReal.one_lt_top
  rw [integral_fintype (f := f) Integrable.of_finite]
  have hpt : ∀ k : Fin D,
      ((uniformOn (Set.univ : Set (Fin D))).real {k}) • f k = (D : ℝ)⁻¹ * f k := by
    intro k
    rw [Measure.real_def, uniformOn_fin_singleton, ENNReal.toReal_inv]
    simp [smul_eq_mul]
  simp_rw [hpt, ← Finset.mul_sum]

private lemma part1 :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n D : ℕ), 0 < n → 0 < D →
      ∀ (X : Fin n → Ω → Fin D) (ε : ℝ), 0 ≤ ε →
        (∀ i, HasLaw (X i) (uniformOn Set.univ) P) →
        (∀ i j, i ≠ j → IndepFun (X i) (X j) P) →
        P {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε} ≤
          ENNReal.ofReal (16 * (ε + (D : ℝ)^2) / n) := by
  intro Ω _ P _ n D hn hD X ε hε hlaw hindep
  have : NeZero D := ⟨Nat.ne_of_gt hD⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hε_big : (n : ℝ) / 4 ≤ ε
  · have hbound : 1 ≤ 16 * (ε + (D : ℝ) ^ 2) / n := by
      have hD2 : (0 : ℝ) ≤ (D : ℝ) ^ 2 := sq_nonneg _
      rw [le_div_iff₀ hn_pos]
      nlinarith
    exact le_trans prob_le_one (by simpa using ENNReal.ofReal_le_ofReal hbound)
  · push Not at hε_big
    let X' : Fin n → Ω → Fin D := fun i => (hlaw i).aemeasurable.mk (X i)
    have hX'_meas : ∀ i, Measurable (X' i) := fun i => (hlaw i).aemeasurable.measurable_mk
    have hX'_ae : ∀ i, X i =ᵐ[P] X' i := fun i => (hlaw i).aemeasurable.ae_eq_mk
    have hlaw' : ∀ i, HasLaw (X' i) (uniformOn Set.univ) P := by
      intro i
      refine ⟨(hX'_meas i).aemeasurable, ?_⟩
      rw [← (hlaw i).map_eq]
      exact Measure.map_congr (hX'_ae i).symm
    have hindep' : ∀ i j, i ≠ j → IndepFun (X' i) (X' j) P := fun i j hij =>
      (hindep i j hij).congr (hX'_ae i) (hX'_ae j)
    let Y : Fin n → Ω → ℝ := fun i ω => ((X' i ω).val : ℝ)
    have hY_meas : ∀ i, Measurable (Y i) := fun i =>
      (measurable_from_top : Measurable (fun k : Fin D => ((k : ℕ) : ℝ))).comp (hX'_meas i)
    have hY_bound : ∀ i ω, ‖Y i ω‖ ≤ (D : ℝ) := by
      intro i ω
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact le_of_lt (Nat.cast_lt.mpr (X' i ω).isLt)
    have hY_int : ∀ i, Integrable (Y i) P := fun i =>
      Integrable.of_bound (hY_meas i).aestronglyMeasurable (D : ℝ)
        (Filter.Eventually.of_forall (hY_bound i))
    let μ₀ : ℝ := ((D : ℝ) - 1) / 2
    have hY_exp : ∀ i, (∫ ω, Y i ω ∂P) = μ₀ := by
      intro i
      have hmap := integral_map (μ := P) (hX'_meas i).aemeasurable
        (measurable_from_top : Measurable (fun k : Fin D => ((k : ℕ) : ℝ))).aestronglyMeasurable
      change (∫ ω, ((X' i ω).val : ℝ) ∂P) = μ₀
      rw [← hmap, (hlaw' i).map_eq, integral_uniformOn_fin, sum_fin_val_real]
      have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
      dsimp only [μ₀]
      field_simp [hD_ne]
    let Z : Fin n → Ω → ℝ := fun i ω => Y i ω - μ₀
    have hZ_meas : ∀ i, Measurable (Z i) := fun i => (hY_meas i).sub measurable_const
    have hZ_exp : ∀ i, (∫ ω, Z i ω ∂P) = 0 := by
      intro i
      dsimp only [Z]
      rw [integral_sub (hY_int i) (integrable_const μ₀), hY_exp i, integral_const]
      simp
    have hZ_bound : ∀ i ω, |Z i ω| ≤ (D : ℝ) := by
      intro i ω
      have h0 : (0 : ℝ) ≤ Y i ω := Nat.cast_nonneg _
      have hlt : Y i ω ≤ D := le_of_lt (Nat.cast_lt.mpr (X' i ω).isLt)
      have hμ0 : 0 ≤ μ₀ := by
        have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
        dsimp only [μ₀]
        linarith
      have hμD : μ₀ ≤ D := by
        have h0' : (0 : ℝ) ≤ D := Nat.cast_nonneg _
        dsimp only [μ₀]
        linarith
      dsimp only [Z]
      rw [abs_le]
      constructor <;> linarith
    have hZ_sq_int : ∀ i, Integrable (fun ω => (Z i ω) ^ 2) P := fun i =>
      Integrable.of_bound ((hZ_meas i).pow_const 2).aestronglyMeasurable ((D : ℝ) ^ 2)
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact sq_le_sq' (by linarith [(abs_le.mp (hZ_bound i ω)).1]) (abs_le.mp (hZ_bound i ω)).2)
    have hZ_int : ∀ i, Integrable (Z i) P := fun i => (hY_int i).sub (integrable_const μ₀)
    have hZ_indep : ∀ i j, i ≠ j → IndepFun (Z i) (Z j) P := by
      intro i j hij
      exact (hindep' i j hij).comp
        (measurable_from_top : Measurable (fun k : Fin D => ((k : ℕ) : ℝ) - μ₀))
        (measurable_from_top : Measurable (fun k : Fin D => ((k : ℕ) : ℝ) - μ₀))
    have hZ_cross : ∀ i j, i ≠ j → (∫ ω, Z i ω * Z j ω ∂P) = 0 := by
      intro i j hij
      have hmul := (hZ_indep i j hij).integral_mul_eq_mul_integral
        (hZ_int i).aestronglyMeasurable (hZ_int j).aestronglyMeasurable
      change (∫ ω, (Z i * Z j) ω ∂P) = 0
      rw [hmul, hZ_exp i, hZ_exp j, mul_zero]
    have hZ_mul_int : ∀ i j, Integrable (fun ω => Z i ω * Z j ω) P := by
      intro i j
      exact Integrable.of_bound ((hZ_meas i).mul (hZ_meas j)).aestronglyMeasurable ((D : ℝ) ^ 2)
        (Filter.Eventually.of_forall fun ω => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, sq]
          exact mul_le_mul (hZ_bound i ω) (hZ_bound j ω) (abs_nonneg _) (Nat.cast_nonneg _))
    let S' : Ω → ℝ := fun ω => ∑ i, Y i ω
    have hS'_meas : Measurable S' := Finset.measurable_sum Finset.univ fun i _ => hY_meas i
    have h_diff_eq : ∀ ω, S' ω - (n : ℝ) * μ₀ = ∑ i, Z i ω := by
      intro ω
      dsimp only [S', Z]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have h_var_eq : (∫ ω, (S' ω - (n : ℝ) * μ₀) ^ 2 ∂P) =
        ∑ i : Fin n, ∫ ω, (Z i ω) ^ 2 ∂P := by
      have hsq : (fun ω => (S' ω - (n : ℝ) * μ₀) ^ 2) =
          fun ω => ∑ i : Fin n, ∑ j : Fin n, Z i ω * Z j ω := by
        ext ω
        rw [h_diff_eq ω, sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      rw [hsq, integral_finsetSum _ (fun i _ =>
        integrable_finsetSum _ fun j _ => hZ_mul_int i j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => hZ_mul_int i j)]
      rw [Finset.sum_eq_single i]
      · simp_rw [← sq]
      · intro j _ hji
        exact hZ_cross i j hji.symm
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    have h_var_le : (∫ ω, (S' ω - (n : ℝ) * μ₀) ^ 2 ∂P) ≤ (n : ℝ) * (D : ℝ) ^ 2 := by
      rw [h_var_eq]
      calc
        ∑ i : Fin n, ∫ ω, (Z i ω) ^ 2 ∂P ≤ ∑ _i : Fin n, (D : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc
            ∫ ω, (Z i ω) ^ 2 ∂P ≤ ∫ _ : Ω, (D : ℝ) ^ 2 ∂P := by
              refine integral_mono (hZ_sq_int i) (integrable_const _) fun ω => ?_
              have hz := hZ_bound i ω
              rw [← sq_abs (Z i ω)]
              exact sq_le_sq' (by linarith [abs_nonneg (Z i ω)]) hz
            _ = (D : ℝ) ^ 2 := by simp
        _ = (n : ℝ) * (D : ℝ) ^ 2 := by simp
    let A := {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε}
    let A' := {ω | |S' ω - (n : ℝ) * D / 2| ≤ ε}
    have hS_ae : (fun ω => ∑ i, ((X i ω).val : ℝ)) =ᵐ[P] S' := by
      have h_all : ∀ i, ∀ᵐ ω ∂P, X i ω = X' i ω := hX'_ae
      rw [← ae_all_iff] at h_all
      filter_upwards [h_all] with ω hω
      simp [S', Y, hω]
    have hA_ae : A =ᵐ[P] A' := by
      filter_upwards [hS_ae] with ω hω
      change (ω ∈ A) = (ω ∈ A')
      simp [A, A', hω]
    have hPA : P A = P A' := measure_congr hA_ae
    have hA'_meas : MeasurableSet A' :=
      (measurable_abs.comp (hS'_meas.sub measurable_const)) measurableSet_Iic
    have hA'_sub : ∀ ω ∈ A', ((n : ℝ) / 4) ^ 2 ≤ (S' ω - (n : ℝ) * μ₀) ^ 2 := by
      intro ω hω
      simp only [A', Set.mem_ofPred_eq] at hω
      have hsub : (n : ℝ) / 2 = (S' ω - (n : ℝ) * μ₀) - (S' ω - (n : ℝ) * D / 2) := by
        dsimp only [μ₀]
        ring
      have htri : |(n : ℝ) / 2| ≤ |S' ω - (n : ℝ) * μ₀| + |S' ω - (n : ℝ) * D / 2| := by
        rw [hsub]
        exact abs_sub _ _
      rw [abs_of_nonneg (div_nonneg hn_pos.le (by norm_num))] at htri
      have hge : (n : ℝ) / 4 ≤ |S' ω - (n : ℝ) * μ₀| := by linarith
      rw [← sq_abs (S' ω - (n : ℝ) * μ₀)]
      exact sq_le_sq' (by linarith [hn_pos]) hge
    have h_int_sq : Integrable (fun ω => (S' ω - (n : ℝ) * μ₀) ^ 2) P := by
      have h_eq : (fun ω => (S' ω - (n : ℝ) * μ₀) ^ 2) =
          fun ω => ∑ i : Fin n, ∑ j : Fin n, Z i ω * Z j ω := by
        ext ω
        rw [h_diff_eq ω, sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      rw [h_eq]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hZ_mul_int i j
    have hcheb : ((n : ℝ) / 4) ^ 2 * P.real A' ≤ ∫ ω, (S' ω - (n : ℝ) * μ₀) ^ 2 ∂P := by
      have h1 : ((n : ℝ) / 4) ^ 2 * P.real A' =
          ∫ ω in A', ((n : ℝ) / 4) ^ 2 ∂P := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [h1]
      calc
        ∫ ω in A', ((n : ℝ) / 4) ^ 2 ∂P ≤ ∫ ω in A', (S' ω - (n : ℝ) * μ₀) ^ 2 ∂P := by
          refine setIntegral_mono_on (integrable_const _).integrableOn
            h_int_sq.integrableOn hA'_meas hA'_sub
        _ ≤ ∫ ω, (S' ω - (n : ℝ) * μ₀) ^ 2 ∂P :=
          setIntegral_le_integral h_int_sq (Filter.Eventually.of_forall fun ω => sq_nonneg _)
    have hP_real : (P A').toReal ≤ 16 * (D : ℝ) ^ 2 / n := by
      have h1 : ((n : ℝ) / 4) ^ 2 * (P A').toReal ≤ (n : ℝ) * (D : ℝ) ^ 2 := by
        rw [← Measure.real_def]
        exact le_trans hcheb h_var_le
      rw [le_div_iff₀ hn_pos]
      nlinarith
    have hP_le : (P A').toReal ≤ 16 * (ε + (D : ℝ) ^ 2) / n := by
      refine le_trans hP_real ?_
      exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    rw [hPA, ← ENNReal.ofReal_toReal (measure_ne_top P A')]
    exact ENNReal.ofReal_le_ofReal hP_le

private lemma part2 :
    ∀ n : ℕ, 0 < n →
      let P : Measure (Fin 2) := uniformOn Set.univ
      ∃ X : Fin n → Fin 2 → Fin 2,
        (∀ i, HasLaw (X i) (uniformOn Set.univ) P) ∧
        P {ω | (∑ i, ((X i ω).val : ℝ)) = (n : ℝ) * 2 / 2} = 1/2 := by
  intro n hn P
  refine ⟨fun _ ω => ω, fun _ => ⟨aemeasurable_id, Measure.map_id⟩, ?_⟩
  have hset : {ω : Fin 2 | (∑ _ : Fin n, ((ω).val : ℝ)) = (n : ℝ) * 2 / 2} = {(1 : Fin 2)} := by
    ext ω
    fin_cases ω
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.isValue,
        CharP.cast_eq_zero, Finset.sum_const_zero]
      constructor
      · intro h
        have h0 : (n : ℝ) = 0 := by linarith
        exact ((Nat.cast_ne_zero.mpr hn.ne') h0).elim
      · intro h
        exact absurd h (by decide)
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.isValue,
        Nat.cast_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      constructor
      · intro _
        rfl
      · intro _
        ring
  rw [hset]
  change (uniformOn (Set.univ : Set (Fin 2))) {(1 : Fin 2)} = 1 / 2
  rw [uniformOn_fin_singleton]
  norm_num

end OMA.P_mo_270707

theorem OMA.solution : type_of% @OMA.S_mo_270707.main :=
  ⟨OMA.P_mo_270707.part1, OMA.P_mo_270707.part2⟩
