import OMAStatements.S_mo_308811
import Mathlib

open MeasureTheory

namespace OMA.S_mo_308811

private def T6 (x : ZMod 6) : ZMod 6 := x + 1

private def f6 (x : ZMod 6) : ℝ := if x = 2 then 0 else 1

private lemma T6_iter (i : ℕ) (x : ZMod 6) : T6^[i] x = x + (i : ZMod 6) := by
  induction i generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, T6]
    push_cast
    ring

private lemma f6_nonneg (x : ZMod 6) : 0 ≤ f6 x := by
  unfold f6; split_ifs <;> norm_num

private lemma one_le_maxFun (e : ℕ) (ω : ZMod 6) :
    (1 : ENNReal) ≤ maxFun e 1 T6 f6 ω := by
  have hstep : ∀ n : ℕ, 1 ≤ n →
      (∑ i ∈ Finset.Ico (2 ^ n) (2 * 2 ^ n), f6 (T6^[i] ω)) / (2 ^ n : ℝ) = 1 →
      (1 : ENNReal) ≤ maxFun e 1 T6 f6 ω := by
    intro n hn hval
    unfold maxFun
    refine le_trans ?_ (le_iSup₂_of_le n hn le_rfl)
    have hsub : Finset.Ico (2 ^ n) (2 * 2 ^ n) ⊆
        Finset.Ico ((2 * 1 - 1) * 2 ^ n) (2 * 1 * 2 ^ n + e) := by
      simpa using Finset.Ico_subset_Ico_right (Nat.le_add_right (2 * 2 ^ n) e)
    have hsum_le : ∑ i ∈ Finset.Ico (2 ^ n) (2 * 2 ^ n), f6 (T6^[i] ω) ≤
        ∑ i ∈ Finset.Ico ((2 * 1 - 1) * 2 ^ n) (2 * 1 * 2 ^ n + e), f6 (T6^[i] ω) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => f6_nonneg _)
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.Ico ((2 * 1 - 1) * 2 ^ n) (2 * 1 * 2 ^ n + e), f6 (T6^[i] ω) :=
      Finset.sum_nonneg (fun _ _ => f6_nonneg _)
    rw [abs_of_nonneg hsum_nn]
    have hge1 : (1 : ℝ) ≤ (∑ i ∈ Finset.Ico ((2 * 1 - 1) * 2 ^ n) (2 * 1 * 2 ^ n + e),
        f6 (T6^[i] ω)) / (2 ^ n : ℝ) := by
      rw [← hval]
      exact div_le_div_of_nonneg_right hsum_le (by positivity)
    simpa using ENNReal.ofReal_le_ofReal hge1
  fin_cases ω
  · apply hstep 2 (by norm_num)
    have hI : Finset.Ico (2 ^ 2) (2 * 2 ^ 2) = {4, 5, 6, 7} := by decide
    rw [hI]
    simp only [Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6, 7} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7} : Finset ℕ)),
      Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7} : Finset ℕ)),
      Finset.sum_singleton, f6]
    have h4 : T6^[4] (0 : ZMod 6) ≠ 2 := by decide
    have h5 : T6^[5] (0 : ZMod 6) ≠ 2 := by decide
    have h6 : T6^[6] (0 : ZMod 6) ≠ 2 := by decide
    have h7 : T6^[7] (0 : ZMod 6) ≠ 2 := by decide
    change ((if T6^[4] (0 : ZMod 6) = 2 then 0 else 1) +
      ((if T6^[5] (0 : ZMod 6) = 2 then 0 else 1) +
        ((if T6^[6] (0 : ZMod 6) = 2 then 0 else 1) +
          (if T6^[7] (0 : ZMod 6) = 2 then 0 else 1)))) / (2 ^ 2 : ℝ) = 1
    simp only [h4, h5, h6, h7, ↓reduceIte]
    norm_num
  · apply hstep 1 (by norm_num)
    have hI : Finset.Ico (2 ^ 1) (2 * 2 ^ 1) = {2, 3} := by decide
    rw [hI]
    simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
      Finset.sum_singleton, f6]
    have h2 : T6^[2] (1 : ZMod 6) ≠ 2 := by decide
    have h3 : T6^[3] (1 : ZMod 6) ≠ 2 := by decide
    change ((if T6^[2] (1 : ZMod 6) = 2 then 0 else 1) +
      (if T6^[3] (1 : ZMod 6) = 2 then 0 else 1)) / (2 ^ 1 : ℝ) = 1
    simp only [h2, h3, ↓reduceIte]
    norm_num
  · apply hstep 1 (by norm_num)
    have hI : Finset.Ico (2 ^ 1) (2 * 2 ^ 1) = {2, 3} := by decide
    rw [hI]
    simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
      Finset.sum_singleton, f6]
    have h2 : T6^[2] (2 : ZMod 6) ≠ 2 := by decide
    have h3 : T6^[3] (2 : ZMod 6) ≠ 2 := by decide
    change ((if T6^[2] (2 : ZMod 6) = 2 then 0 else 1) +
      (if T6^[3] (2 : ZMod 6) = 2 then 0 else 1)) / (2 ^ 1 : ℝ) = 1
    simp only [h2, h3, ↓reduceIte]
    norm_num
  · apply hstep 1 (by norm_num)
    have hI : Finset.Ico (2 ^ 1) (2 * 2 ^ 1) = {2, 3} := by decide
    rw [hI]
    simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
      Finset.sum_singleton, f6]
    have h2 : T6^[2] (3 : ZMod 6) ≠ 2 := by decide
    have h3 : T6^[3] (3 : ZMod 6) ≠ 2 := by decide
    change ((if T6^[2] (3 : ZMod 6) = 2 then 0 else 1) +
      (if T6^[3] (3 : ZMod 6) = 2 then 0 else 1)) / (2 ^ 1 : ℝ) = 1
    simp only [h2, h3, ↓reduceIte]
    norm_num
  · apply hstep 1 (by norm_num)
    have hI : Finset.Ico (2 ^ 1) (2 * 2 ^ 1) = {2, 3} := by decide
    rw [hI]
    simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
      Finset.sum_singleton, f6]
    have h2 : T6^[2] (4 : ZMod 6) ≠ 2 := by decide
    have h3 : T6^[3] (4 : ZMod 6) ≠ 2 := by decide
    change ((if T6^[2] (4 : ZMod 6) = 2 then 0 else 1) +
      (if T6^[3] (4 : ZMod 6) = 2 then 0 else 1)) / (2 ^ 1 : ℝ) = 1
    simp only [h2, h3, ↓reduceIte]
    norm_num
  · apply hstep 2 (by norm_num)
    have hI : Finset.Ico (2 ^ 2) (2 * 2 ^ 2) = {4, 5, 6, 7} := by decide
    rw [hI]
    simp only [Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6, 7} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7} : Finset ℕ)),
      Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7} : Finset ℕ)),
      Finset.sum_singleton, f6]
    have h4 : T6^[4] (5 : ZMod 6) ≠ 2 := by decide
    have h5 : T6^[5] (5 : ZMod 6) ≠ 2 := by decide
    have h6 : T6^[6] (5 : ZMod 6) ≠ 2 := by decide
    have h7 : T6^[7] (5 : ZMod 6) ≠ 2 := by decide
    change ((if T6^[4] (5 : ZMod 6) = 2 then 0 else 1) +
      ((if T6^[5] (5 : ZMod 6) = 2 then 0 else 1) +
        ((if T6^[6] (5 : ZMod 6) = 2 then 0 else 1) +
          (if T6^[7] (5 : ZMod 6) = 2 then 0 else 1)))) / (2 ^ 2 : ℝ) = 1
    simp only [h4, h5, h6, h7, ↓reduceIte]
    norm_num

private lemma not_MET (e : ℕ) : ¬ MET e := by
  intro hmet
  let _ : MeasurableSpace (ZMod 6) := ⊤
  have hmeas : Measurable T6 := fun _ _ => trivial
  let μ : Measure (ZMod 6) := ENNReal.ofReal (1 / 6) • Measure.count
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.count_apply_finite _ (Set.toFinite _)]
    have hcard : (Set.toFinite (Set.univ : Set (ZMod 6))).toFinset.card = 6 := by
      simp
    rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hmp : MeasurePreserving T6 μ μ := by
    refine ⟨hmeas, ?_⟩
    ext s hs
    rw [Measure.map_apply hmeas hs]
    simp only [μ, Measure.smul_apply, smul_eq_mul,
      Measure.count_apply_finite _ (Set.toFinite _)]
    congr 2
    have hpre : (T6 ⁻¹' s).ncard = s.ncard := by
      have heq : T6 ⁻¹' s = (Equiv.addRight (1 : ZMod 6)).symm '' s := by
        ext x
        simp only [Set.mem_preimage, Set.mem_image, T6, Equiv.addRight_symm_apply]
        constructor
        · intro hx
          exact ⟨x + 1, hx, by ring⟩
        · rintro ⟨y, hy, hxy⟩
          have : x + 1 = y := by linear_combination -hxy
          rwa [this]
      rw [heq, Set.ncard_image_of_injective _ (Equiv.addRight (1 : ZMod 6)).symm.injective]
    rw [← Set.ncard_eq_toFinset_card (T6 ⁻¹' s) (Set.toFinite _),
      ← Set.ncard_eq_toFinset_card s (Set.toFinite _)]
    exact hpre
  have hint : Integrable f6 μ := Integrable.of_finite
  have hineq := hmet (ZMod 6) μ T6 hmp 1 le_rfl f6 hint (11 / 12) (by norm_num)
  have hlhs : μ {ω : ZMod 6 | ENNReal.ofReal (11 / 12) < maxFun e 1 T6 f6 ω} = 1 := by
    have huniv : {ω : ZMod 6 | ENNReal.ofReal (11 / 12) < maxFun e 1 T6 f6 ω} = Set.univ := by
      ext ω
      simp only [Set.mem_univ, iff_true]
      refine lt_of_lt_of_le ?_ (one_le_maxFun e ω)
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    rw [huniv, measure_univ]
  rw [hlhs] at hineq
  have hpt : ∀ u ∈ Set.Ioi (1 : ℝ),
      μ {ω : ZMod 6 | 11 / 12 * u / 2 < |f6 ω|} ≤
        Set.indicator (Set.Ioo (1 : ℝ) (24 / 11)) (fun _ => ENNReal.ofReal (5 / 6)) u := by
    intro u hu
    by_cases hlt : u < 24 / 11
    · rw [Set.indicator_of_mem (show u ∈ Set.Ioo (1 : ℝ) (24 / 11) from ⟨hu, hlt⟩)]
      have hsub : {ω : ZMod 6 | 11 / 12 * u / 2 < |f6 ω|} ⊆ {ω : ZMod 6 | ω ≠ 2} := by
        intro ω hω h2
        change 11 / 12 * u / 2 < |f6 ω| at hω
        rw [h2] at hω
        simp [f6] at hω
        have : (1 : ℝ) < u := hu
        linarith
      refine le_trans (measure_mono hsub) ?_
      simp only [μ, Measure.smul_apply, smul_eq_mul,
        Measure.count_apply_finite _ (Set.toFinite _)]
      have hcard : (Set.toFinite {ω : ZMod 6 | ω ≠ 2}).toFinset.card = 5 := by
        have : (Set.toFinite {ω : ZMod 6 | ω ≠ 2}).toFinset = (Finset.univ.erase (2 : ZMod 6)) := by
          ext x; simp
        rw [this]; decide
      rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    · rw [Set.indicator_of_notMem (fun h => hlt h.2)]
      have hemp : {ω : ZMod 6 | 11 / 12 * u / 2 < |f6 ω|} = ∅ := by
        ext ω
        simp only [Set.mem_empty_iff_false, iff_false]
        change ¬ (11 / 12 * u / 2 < |f6 ω|)
        push_neg
        have hf1 : |f6 ω| ≤ 1 := by unfold f6; split_ifs <;> norm_num
        linarith
      rw [hemp, measure_empty]
  have hrhs : (∫⁻ u in Set.Ioi (1 : ℝ), μ {ω : ZMod 6 | 11 / 12 * u / 2 < |f6 ω|}) ≤
      ENNReal.ofReal (65 / 66) := by
    refine le_trans (setLIntegral_mono' measurableSet_Ioi hpt) ?_
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    have hinter : Set.Ioo (1 : ℝ) (24 / 11) ∩ Set.Ioi (1 : ℝ) = Set.Ioo (1 : ℝ) (24 / 11) :=
      Set.inter_eq_left.mpr (fun _ hx => hx.1)
    rw [hinter, setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hcontra : (1 : ENNReal) ≤ ENNReal.ofReal (65 / 66) := le_trans hineq hrhs
  rw [← ENNReal.ofReal_one] at hcontra
  have hreal : (1 : ℝ) ≤ 65 / 66 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hcontra
  linarith

end OMA.S_mo_308811

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308811.main) := by
  rintro (h1 | h0)
  · exact OMA.S_mo_308811.not_MET 1 h1
  · exact OMA.S_mo_308811.not_MET 0 h0
