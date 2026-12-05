import OMAStatements.S_mo_270707
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA270707

lemma unif_singleton (D : ℕ) (x : Fin D) :
    (uniformOn (Set.univ : Set (Fin D))) {x} = 1 / (D : ℝ≥0∞) := by
  rw [uniformOn_univ]
  simp

lemma sum_range_real (m : ℕ) :
    ∑ k ∈ Finset.range m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma mean_unif (D : ℕ) (hD : 0 < D) :
    ∫ x : Fin D, ((x.val : ℝ)) ∂(uniformOn (Set.univ : Set (Fin D))) = ((D : ℝ) - 1) / 2 := by
  have : NeZero D := ⟨hD.ne'⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin D))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  rw [integral_fintype Integrable.of_finite]
  have h1 : ∀ x : Fin D, (uniformOn (Set.univ : Set (Fin D))).real {x} = 1 / (D : ℝ) := by
    intro x
    rw [Measure.real, unif_singleton]
    simp
  simp only [h1, smul_eq_mul]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (k : ℝ)) D, sum_range_real]
  field_simp

theorem part1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n D : ℕ) (hn : 0 < n) (hD : 0 < D)
    (X : Fin n → Ω → Fin D) (ε : ℝ) (hε : 0 ≤ ε)
    (hlaw : ∀ i, HasLaw (X i) (uniformOn Set.univ) P)
    (hind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P) :
    P {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε} ≤
      ENNReal.ofReal (16 * (ε + (D : ℝ)^2) / n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  by_cases hbig : 1 ≤ 16 * (ε + (D : ℝ)^2) / n
  · calc P {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε} ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (16 * (ε + (D : ℝ)^2) / n) := ENNReal.ofReal_le_ofReal hbig
  push Not at hbig
  have hsmall : 16 * (ε + (D : ℝ)^2) < n := by
    rwa [div_lt_one hnR] at hbig
  let f : Fin D → ℝ := fun x => (x.val : ℝ)
  let Y : Fin n → Ω → ℝ := fun i => f ∘ X i
  have hfm : Measurable f := measurable_of_finite f
  have hYm : ∀ i, AEMeasurable (Y i) P :=
    fun i => hfm.comp_aemeasurable (hlaw i).aemeasurable
  have hYb : ∀ i ω, Y i ω ∈ Set.Icc (0:ℝ) D := by
    intro i ω
    refine ⟨Nat.cast_nonneg _, ?_⟩
    show ((X i ω).val : ℝ) ≤ D
    exact_mod_cast (X i ω).isLt.le
  have hYL : ∀ i, MemLp (Y i) 2 P := by
    intro i
    refine MemLp.of_bound (hYm i).aestronglyMeasurable D
      (Filter.Eventually.of_forall fun ω => ?_)
    have := hYb i ω
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2
  have hYmean : ∀ i, P[Y i] = ((D:ℝ) - 1) / 2 := by
    intro i
    show P[f ∘ X i] = ((D:ℝ) - 1) / 2
    rw [(hlaw i).integral_comp hfm.aestronglyMeasurable]
    exact mean_unif D hD
  have hYvar : ∀ i, variance (Y i) P ≤ (D:ℝ)^2 := by
    intro i
    have := variance_le_sq_of_bounded (μ := P) (a := 0) (b := D)
      (Filter.Eventually.of_forall (hYb i)) (hYm i)
    calc variance (Y i) P ≤ (((D:ℝ) - 0) / 2)^2 := this
      _ ≤ (D:ℝ)^2 := by nlinarith
  have hSL : MemLp (∑ i, Y i) 2 P := memLp_finsetSum' _ (fun i _ => hYL i)
  have hSmean : P[∑ i, Y i] = n * (((D:ℝ) - 1) / 2) := by
    have : (∑ i, Y i) = fun ω => ∑ i, Y i ω := by
      ext ω; simp
    rw [this, integral_finsetSum _ (fun i _ => (hYL i).integrable one_le_two)]
    simp [hYmean]
  have hSvar : variance (∑ i, Y i) P ≤ n * (D:ℝ)^2 := by
    rw [IndepFun.variance_sum (fun i _ => hYL i)]
    · calc ∑ i, variance (Y i) P ≤ ∑ i : Fin n, (D:ℝ)^2 :=
            Finset.sum_le_sum fun i _ => hYvar i
        _ = n * (D:ℝ)^2 := by simp
    · intro i _ j _ hij
      exact (hind i j hij).comp hfm hfm
  have hc : (0:ℝ) < 7 * n / 16 := by positivity
  have hcheb := meas_ge_le_variance_div_sq hSL hc
  have hsub : {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε} ⊆
      {ω | 7 * (n:ℝ) / 16 ≤ |(∑ i, Y i) ω - P[∑ i, Y i]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hSω : (∑ i, Y i) ω = ∑ i, ((X i ω).val : ℝ) := by
      simp [Y, f]
    rw [hSmean, hSω]
    have h1 := (abs_le.mp hω).1
    have hD2 : (0:ℝ) ≤ (D:ℝ)^2 := sq_nonneg _
    refine le_trans ?_ (le_abs_self _)
    nlinarith
  calc P {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε}
      ≤ P {ω | 7 * (n:ℝ) / 16 ≤ |(∑ i, Y i) ω - P[∑ i, Y i]|} := measure_mono hsub
    _ ≤ ENNReal.ofReal (variance (∑ i, Y i) P / (7 * n / 16)^2) := hcheb
    _ ≤ ENNReal.ofReal (16 * (ε + (D : ℝ)^2) / n) := by
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_div_iff₀ (by positivity) hnR]
      have h3 : 0 ≤ (n:ℝ)^2 * (33 * (D:ℝ)^2 + 49 * ε) := by positivity
      nlinarith

theorem part2 (n : ℕ) (hn : 0 < n) :
    let P : Measure (Fin 2) := uniformOn Set.univ
    ∃ X : Fin n → Fin 2 → Fin 2,
      (∀ i, HasLaw (X i) (uniformOn Set.univ) P) ∧
      P {ω | (∑ i, ((X i ω).val : ℝ)) = (n : ℝ) * 2 / 2} = 1/2 := by
  intro P
  refine ⟨fun _ => id, fun i => HasLaw.id, ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hset : {ω : Fin 2 | (∑ _i : Fin n, (((id ω : Fin 2)).val : ℝ)) = (n : ℝ) * 2 / 2}
      = {1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, id]
    fin_cases ω
    · simp
      exact hnR.ne
    · simp
  rw [hset]
  show (uniformOn (Set.univ : Set (Fin 2))) {1} = 1 / 2
  rw [unif_singleton]
  simp

end OMA270707

theorem OMA.solution : type_of% @OMA.S_mo_270707.main := by
  refine ⟨?_, ?_⟩
  · intro Ω _ P _ n D hn hD X ε hε hlaw hind
    exact OMA270707.part1 Ω P n D hn hD X ε hε hlaw hind
  · intro n hn
    exact OMA270707.part2 n hn
