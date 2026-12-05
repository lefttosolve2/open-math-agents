import OMAStatements.S_mo_270707

namespace OMA.P_mo_270707

open OMA.S_mo_270707 MeasureTheory ProbabilityTheory
open scoped ENNReal

private lemma sum_fin_val_real (D : ℕ) :
    2 * (∑ x : Fin D, (x.val : ℝ)) = (D : ℝ) * ((D : ℝ) - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ)) D]
  induction D with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma integral_uniformOn_fin_aux {D : ℕ} [Nonempty (Fin D)] (f : Fin D → ℝ) :
    ∫ x : Fin D, f x ∂(uniformOn (Set.univ : Set (Fin D))) = (∑ x : Fin D, f x) / (D : ℝ) := by
  rw [integral_fintype (Integrable.of_finite)]
  have hmeas : ∀ x : Fin D, ((uniformOn (Set.univ : Set (Fin D))) {x}).toReal = (D : ℝ)⁻¹ := by
    intro x
    rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]
  simp_rw [Measure.real_def, hmeas, smul_eq_mul]
  rw [← Finset.mul_sum, inv_mul_eq_div]

private lemma integral_uniformOn_fin {D : ℕ} (hD : 0 < D) (f : Fin D → ℝ) :
    ∫ x : Fin D, f x ∂(uniformOn (Set.univ : Set (Fin D))) = (∑ x : Fin D, f x) / (D : ℝ) :=
  @integral_uniformOn_fin_aux D ⟨⟨0, hD⟩⟩ f

theorem solution :
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n D : ℕ), 0 < n → 0 < D →
      ∀ (X : Fin n → Ω → Fin D) (ε : ℝ), 0 ≤ ε →
        (∀ i, HasLaw (X i) (uniformOn Set.univ) P) →
        (∀ i j, i ≠ j → IndepFun (X i) (X j) P) →
        P {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε} ≤
          ENNReal.ofReal (16 * (ε + (D : ℝ) ^ 2) / n)) ∧
    (∀ n : ℕ, 0 < n →
      let P : Measure (Fin 2) := uniformOn Set.univ
      ∃ X : Fin n → Fin 2 → Fin 2,
        (∀ i, HasLaw (X i) (uniformOn Set.univ) P) ∧
        P {ω | (∑ i, ((X i ω).val : ℝ)) = (n : ℝ) * 2 / 2} = 1 / 2) := by
  constructor
  · intro Ω _ P _ n D hn hD X ε hε hLaw hIndep
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    let E : Set Ω := {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε}
    by_cases hε_big : (n : ℝ) / 4 ≤ ε
    · have h1_le : (1 : ℝ) ≤ 16 * (ε + (D : ℝ) ^ 2) / n := by
        rw [le_div_iff₀ hn_pos]
        have hD2 : 0 ≤ (D : ℝ) ^ 2 := sq_nonneg _
        linarith
      calc
        P E ≤ P Set.univ := measure_mono (Set.subset_univ E)
        _ = 1 := measure_univ
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (16 * (ε + (D : ℝ) ^ 2) / n) := ENNReal.ofReal_le_ofReal h1_le
    · push Not at hε_big
      let μ : ℝ := ((D : ℝ) - 1) / 2
      let φ : Fin D → ℝ := fun x => (x.val : ℝ) - μ
      let Z : Fin n → Ω → ℝ := fun i => φ ∘ X i
      have hZ_meas : ∀ i, AEStronglyMeasurable (Z i) P := fun i =>
        (measurable_from_top.comp_aemeasurable (hLaw i).aemeasurable).aestronglyMeasurable
      have hZ_bound : ∀ i ω, |Z i ω| ≤ (D : ℝ) / 2 := by
        intro i ω
        have hlt : (X i ω).val < D := (X i ω).isLt
        have hge : (0 : ℝ) ≤ ((X i ω).val : ℝ) := Nat.cast_nonneg _
        have hle : ((X i ω).val : ℝ) ≤ (D : ℝ) - 1 := by
          have : (X i ω).val + 1 ≤ D := hlt
          have hcast : ((X i ω).val : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast this
          linarith
        rw [abs_le]
        dsimp only [Z, φ, μ, Function.comp_apply]
        constructor <;> linarith
      have hZ_int : ∀ i, Integrable (Z i) P := fun i =>
        Integrable.of_bound (hZ_meas i) ((D : ℝ) / 2)
          (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hZ_bound i ω)
      have hZ_mean : ∀ i, ∫ ω, Z i ω ∂P = 0 := by
        intro i
        have hcomp : ∫ ω, Z i ω ∂P = ∫ x : Fin D, φ x ∂(uniformOn (Set.univ : Set (Fin D))) :=
          (hLaw i).integral_comp measurable_from_top.aestronglyMeasurable
        rw [hcomp, integral_uniformOn_fin hD]
        have hsum : ∑ x : Fin D, φ x = 0 := by
          simp only [φ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          have h2 := sum_fin_val_real D
          dsimp only [μ]
          linarith
        rw [hsum, zero_div]
      have hZ_prod_int : ∀ i j, Integrable (fun ω => Z i ω * Z j ω) P := fun i j =>
        Integrable.of_bound ((hZ_meas i).mul (hZ_meas j)) (((D : ℝ) / 2) * ((D : ℝ) / 2))
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hZ_bound i ω) (hZ_bound j ω) (abs_nonneg _) (by positivity))
      have hZ_cross : ∀ i j, i ≠ j → ∫ ω, Z i ω * Z j ω ∂P = 0 := by
        intro i j hij
        have hind : IndepFun (Z i) (Z j) P := by
          change IndepFun (φ ∘ X i) (φ ∘ X j) P
          exact (hIndep i j hij).comp measurable_from_top measurable_from_top
        rw [hind.integral_fun_mul_eq_mul_integral (hZ_meas i) (hZ_meas j), hZ_mean i, hZ_mean j,
          mul_zero]
      have hZ_sq_le : ∀ i, ∫ ω, (Z i ω) * (Z i ω) ∂P ≤ (D : ℝ) ^ 2 / 4 := by
        intro i
        have hle : ∀ ω, Z i ω * Z i ω ≤ (D : ℝ) ^ 2 / 4 := by
          intro ω
          have habs := hZ_bound i ω
          have hsq : |Z i ω| ^ 2 ≤ ((D : ℝ) / 2) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
          rw [sq_abs] at hsq
          nlinarith
        calc
          ∫ ω, Z i ω * Z i ω ∂P ≤ ∫ _ : Ω, ((D : ℝ) ^ 2 / 4) ∂P :=
            integral_mono (hZ_prod_int i i) (integrable_const _) hle
          _ = (D : ℝ) ^ 2 / 4 := by simp
      have hsum_sq_eq : ∀ ω, (∑ i : Fin n, Z i ω) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, Z i ω * Z j ω := by
        intro ω
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      have hsum_sq_int : Integrable (fun ω => (∑ i : Fin n, Z i ω) ^ 2) P := by
        simp_rw [hsum_sq_eq]
        exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hZ_prod_int i j
      have hvar_le : ∫ ω, (∑ i : Fin n, Z i ω) ^ 2 ∂P ≤ (n : ℝ) * (D : ℝ) ^ 2 / 4 := by
        simp_rw [hsum_sq_eq]
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hZ_prod_int i j]
        have hinner : ∀ i : Fin n,
            ∫ ω, (∑ j : Fin n, Z i ω * Z j ω) ∂P = ∫ ω, Z i ω * Z i ω ∂P := by
          intro i
          rw [integral_finsetSum _ fun j _ => hZ_prod_int i j]
          rw [Finset.sum_eq_single i]
          · intro j _ hji
            exact hZ_cross i j hji.symm
          · intro hi
            exact (hi (Finset.mem_univ i)).elim
        simp_rw [hinner]
        calc
          ∑ i : Fin n, ∫ ω, Z i ω * Z i ω ∂P ≤ ∑ _ : Fin n, ((D : ℝ) ^ 2 / 4) :=
            Finset.sum_le_sum fun i _ => hZ_sq_le i
          _ = (n : ℝ) * (D : ℝ) ^ 2 / 4 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
      have hE_sub : E ⊆ {ω | ENNReal.ofReal (((n : ℝ) / 4) ^ 2) ≤
          ENNReal.ofReal ((∑ i : Fin n, Z i ω) ^ 2)} := by
        intro ω hω
        have habs : |(∑ i : Fin n, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε := hω
        have hlow : (n : ℝ) * D / 2 - ε ≤ ∑ i : Fin n, ((X i ω).val : ℝ) := by
          linarith [(abs_le.mp habs).1]
        have hsumZ : ∑ i : Fin n, Z i ω = (∑ i : Fin n, ((X i ω).val : ℝ)) - (n : ℝ) * μ := by
          simp only [Z, φ, Function.comp_apply, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hZ_ge : (n : ℝ) / 4 ≤ ∑ i : Fin n, Z i ω := by
          rw [hsumZ]
          dsimp only [μ]
          linarith
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hZ_ge 2)
      have haemeas_sq : AEMeasurable (fun ω => ENNReal.ofReal ((∑ i : Fin n, Z i ω) ^ 2)) P :=
        ENNReal.measurable_ofReal.comp_aemeasurable hsum_sq_int.aestronglyMeasurable.aemeasurable
      have hmarkov : ENNReal.ofReal (((n : ℝ) / 4) ^ 2) * P E ≤
          ∫⁻ ω, ENNReal.ofReal ((∑ i : Fin n, Z i ω) ^ 2) ∂P := by
        calc
          ENNReal.ofReal (((n : ℝ) / 4) ^ 2) * P E
              ≤ ENNReal.ofReal (((n : ℝ) / 4) ^ 2) *
                  P {ω | ENNReal.ofReal (((n : ℝ) / 4) ^ 2) ≤
                    ENNReal.ofReal ((∑ i : Fin n, Z i ω) ^ 2)} :=
                mul_le_mul_of_nonneg_left (measure_mono hE_sub) zero_le
          _ ≤ ∫⁻ ω, ENNReal.ofReal ((∑ i : Fin n, Z i ω) ^ 2) ∂P :=
                mul_meas_ge_le_lintegral₀ haemeas_sq _
      have hlint_eq : ∫⁻ ω, ENNReal.ofReal ((∑ i : Fin n, Z i ω) ^ 2) ∂P =
          ENNReal.ofReal (∫ ω, (∑ i : Fin n, Z i ω) ^ 2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hsum_sq_int
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
      rw [hlint_eq] at hmarkov
      have hc_pos : (0 : ℝ) < ((n : ℝ) / 4) ^ 2 := by positivity
      have hc_ne0 : ENNReal.ofReal (((n : ℝ) / 4) ^ 2) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hc_pos).ne'
      have hc_netop : ENNReal.ofReal (((n : ℝ) / 4) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hle_div : P E ≤ ENNReal.ofReal ((n : ℝ) * (D : ℝ) ^ 2 / 4) /
          ENNReal.ofReal (((n : ℝ) / 4) ^ 2) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hc_ne0) (Or.inl hc_netop), mul_comm]
        exact hmarkov.trans (ENNReal.ofReal_le_ofReal hvar_le)
      have hdiv_eq : ENNReal.ofReal ((n : ℝ) * (D : ℝ) ^ 2 / 4) /
          ENNReal.ofReal (((n : ℝ) / 4) ^ 2) =
          ENNReal.ofReal (((n : ℝ) * (D : ℝ) ^ 2 / 4) / (((n : ℝ) / 4) ^ 2)) :=
        (ENNReal.ofReal_div_of_pos hc_pos).symm
      rw [hdiv_eq] at hle_div
      refine hle_div.trans (ENNReal.ofReal_le_ofReal ?_)
      have hsimp : ((n : ℝ) * (D : ℝ) ^ 2 / 4) / (((n : ℝ) / 4) ^ 2) = 4 * (D : ℝ) ^ 2 / n := by
        field_simp [hn_pos.ne']
      rw [hsimp]
      exact div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
  · intro n hn
    let P : Measure (Fin 2) := uniformOn Set.univ
    refine ⟨fun _ => id, fun _ => HasLaw.id, ?_⟩
    have hset : {ω : Fin 2 | (∑ _ : Fin n, (ω.val : ℝ)) = (n : ℝ) * 2 / 2} = ({(1 : Fin 2)} : Set (Fin 2)) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      fin_cases ω
      · have h0n : (0 : ℝ) ≠ (n : ℝ) := ne_of_lt (Nat.cast_pos.mpr hn)
        simp [h0n]
      · simp
    dsimp only [id]
    rw [hset]
    change uniformOn (Set.univ : Set (Fin 2)) {1} = 1 / 2
    rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
    norm_num

end OMA.P_mo_270707

theorem OMA.solution : type_of% @OMA.S_mo_270707.main := OMA.P_mo_270707.solution
