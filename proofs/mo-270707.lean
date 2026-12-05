import OMAStatements.S_mo_270707
open OMA.S_mo_270707
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace OMAAux_S_mo_270707
open MeasureTheory ProbabilityTheory
open scoped ENNReal
theorem main_aux :
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n D : ℕ), 0 < n → 0 < D →
      ∀ (X : Fin n → Ω → Fin D) (ε : ℝ), 0 ≤ ε →
        (∀ i, HasLaw (X i) (uniformOn Set.univ) P) →
        (∀ i j, i ≠ j → IndepFun (X i) (X j) P) →
        P {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε} ≤
          ENNReal.ofReal (16 * (ε + (D : ℝ)^2) / n)) ∧
    (∀ n : ℕ, 0 < n →
      let P : Measure (Fin 2) := uniformOn Set.univ
      ∃ X : Fin n → Fin 2 → Fin 2,
        (∀ i, HasLaw (X i) (uniformOn Set.univ) P) ∧
        P {ω | (∑ i, ((X i ω).val : ℝ)) = (n : ℝ) * 2 / 2} = 1/2)  := by
  constructor
  · intro Ω _ P _ n D hn hD X ε hε hlaw hind
    let Y : Fin n → Ω → ℝ := fun i ω => ((X i ω).val : ℝ)
    have hXm : ∀ i, AEMeasurable (X i) P := fun i => (hlaw i).aemeasurable
    have hval : Measurable (fun d : Fin D => (d.val : ℝ)) := measurable_of_countable _
    have hYm : ∀ i, AEStronglyMeasurable (Y i) P := fun i =>
      (hval.comp_aemeasurable (hXm i)).aestronglyMeasurable
    have hbd : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0:ℝ) D := by
      intro i
      refine Filter.Eventually.of_forall fun ω => ⟨Nat.cast_nonneg _, ?_⟩
      show ((X i ω).val : ℝ) ≤ (D:ℝ)
      exact_mod_cast (X i ω).isLt.le
    have hL2 : ∀ i, MemLp (Y i) 2 P := fun i => memLp_of_bounded (hbd i) (hYm i) 2
    have hmean : ∀ i, ∫ ω, Y i ω ∂P = ((D:ℝ) - 1) / 2 := by
      intro i
      have : NeZero D := ⟨hD.ne'⟩
      have h1 := (hlaw i).integral_comp (f := fun d : Fin D => (d.val : ℝ)) hval.aestronglyMeasurable
      change ∫ ω, Y i ω ∂P = ∫ d : Fin D, (d.val : ℝ) ∂(uniformOn Set.univ) at h1
      have hu : uniformOn (Set.univ : Set (Fin D)) = (Fintype.card (Fin D) : ℝ≥0∞)⁻¹ • Measure.count := by
        ext s
        rw [uniformOn_univ, Measure.smul_apply, ENNReal.div_eq_inv_mul, smul_eq_mul]
      rw [h1, hu, integral_smul_measure, integral_count]
      have s : ∑ d : Fin D, (d.val : ℝ) = (D:ℝ) * ((D:ℝ) - 1) / 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => (k:ℝ))]
        have : ∀ m : ℕ, ∑ k ∈ Finset.range m, (k:ℝ) = (m:ℝ) * ((m:ℝ) - 1) / 2 := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            ring
        exact this D
      rw [s, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
      have : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
      field_simp
    have hvar : ∀ i, variance (Y i) P ≤ (D:ℝ)^2 := by
      intro i
      have := variance_le_sq_of_bounded (hbd i) (hYm i).aemeasurable
      refine le_trans this ?_
      have hD0 : (0:ℝ) ≤ D := Nat.cast_nonneg _
      nlinarith
    have hsumL : MemLp (∑ i, Y i) 2 P := memLp_finsetSum' _ (fun i _ => hL2 i)
    have hV : variance (∑ i, Y i) P ≤ (n:ℝ) * (D:ℝ)^2 := by
      rw [IndepFun.variance_sum (fun i _ => hL2 i)]
      · refine le_trans (Finset.sum_le_sum fun i _ => hvar i) ?_
        simp
      · intro i _ j _ hij
        exact (hind i j hij).comp hval hval
    have hES : ∫ ω, (∑ i, Y i) ω ∂P = (n:ℝ) * (((D:ℝ) - 1) / 2) := by
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ (fun i _ => (hL2 i).integrable one_le_two)]
      simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnR : (0:ℝ) < n := by exact_mod_cast hn
    have hDR : (1:ℝ) ≤ D := by exact_mod_cast hD
    by_cases hbig : (n:ℝ) / 4 < ε
    · refine le_trans prob_le_one ?_
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ hnR]
      nlinarith [sq_nonneg (D:ℝ)]
    push Not at hbig
    have hc : (0:ℝ) < n / 4 := by linarith
    have cheb := meas_ge_le_variance_div_sq hsumL hc
    refine le_trans (measure_mono ?_) (le_trans cheb (ENNReal.ofReal_le_ofReal ?_))
    · intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      rw [hES, Finset.sum_apply]
      have e : ∑ i, Y i ω = ∑ i, ((X i ω).val : ℝ) := rfl
      rw [e]
      rw [abs_le] at hω
      rw [le_abs]
      left
      nlinarith [hω.1]
    · rw [div_le_div_iff₀ (by positivity) hnR]
      have a := mul_le_mul_of_nonneg_right hV hnR.le
      nlinarith [mul_nonneg (mul_nonneg hnR.le hnR.le) hε, mul_nonneg (mul_nonneg hnR.le hnR.le) (sq_nonneg (D:ℝ))]
  · intro n hn P
    have : IsProbabilityMeasure P := uniformOn_isProbabilityMeasure Set.finite_univ Set.univ_nonempty
    refine ⟨fun _ ω => ω, fun i => ?_, ?_⟩
    · exact ⟨measurable_id.aemeasurable, Measure.map_id⟩
    · have e : {ω : Fin 2 | (∑ _i : Fin n, ((ω.val : ℕ) : ℝ)) = (n : ℝ) * 2 / 2} = {1} := by
        ext ω
        have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        simp only [Set.mem_setOf_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Set.mem_singleton_iff]
        rw [mul_div_assoc, div_self (two_ne_zero), mul_one]
        fin_cases ω
        · simp [hnR.symm]
        · simp
      rw [e]
      show uniformOn Set.univ {(1 : Fin 2)} = 1/2
      rw [uniformOn_univ]
      simp
end OMAAux_S_mo_270707

theorem OMA.solution : type_of% @OMA.S_mo_270707.main := by exact @OMAAux_S_mo_270707.main_aux
