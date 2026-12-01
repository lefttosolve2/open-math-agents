import OMAStatements.S_mo_469677
import Mathlib

open MeasureTheory Set
open scoped ENNReal NNReal

theorem OMA.C469677.half_mul (a : ℝ≥0∞) : (2 : ℝ≥0∞)⁻¹ * (2 * a) = a := by
  rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

theorem OMA.C469677.lint (a b : ℝ) (c : ℝ≥0∞) (ha : 1 ≤ a) (hb : b = a + 1) :
    ∫⁻ t in Ici (1 : ℝ), (Ioo a b).indicator (fun _ => c) t = c := by
  rw [lintegral_indicator_const measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr (fun x hx => Set.mem_Ici.mpr (ha.trans hx.1.le)), Real.volume_Ioo, hb]
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469677.main) := by
  intro h
  obtain ⟨F, hF1, hF2⟩ : ∃ F : Filtration ℝ Bool.instMeasurableSpace,
      (∀ s : ℝ, 1 / 2 ≤ s → F s = ⊤) ∧ (∀ s : ℝ, s < 1 / 2 → F s = ⊥) := by
    classical
    refine ⟨⟨fun s => if (1 : ℝ) / 2 ≤ s then ⊤ else ⊥, ?_, ?_⟩, ?_, ?_⟩
    · intro a b hab
      dsimp only
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.trans hab) h2
      · exact bot_le
      · exact le_rfl
    · intro i
      exact le_top
    · intro s hs
      show (if (1 : ℝ) / 2 ≤ s then ⊤ else ⊥) = _
      rw [if_pos hs]
    · intro s hs
      show (if (1 : ℝ) / 2 ≤ s then ⊤ else ⊥) = _
      rw [if_neg (not_le.mpr hs)]
  obtain ⟨P, hPprob, hPint⟩ : ∃ P : Measure Bool, IsProbabilityMeasure P ∧
      ∀ f : Bool → ℝ≥0∞, ∫⁻ ω, f ω ∂P = 2⁻¹ * f true + 2⁻¹ * f false := by
    refine ⟨(2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false), ⟨?_⟩, ?_⟩
    · simp only [Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
      rw [one_add_one_eq_two]
      exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
    · intro f
      rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul, mul_add]
  have := hPprob
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ → Bool → ℝ≥0∞, ∀ n t ω, X n t ω =
      if n = 1 then (Ioo (1 : ℝ) 2).indicator (fun _ => if ω then 8 else 4) t
      else if n = 2 then (Ioo (2 : ℝ) 3).indicator (fun _ => if ω then 0 else 8) t else 0 :=
    ⟨_, fun _ _ _ => rfl⟩
  have hX1 : ∀ t ω, X 1 t ω = (Ioo (1 : ℝ) 2).indicator (fun _ => if ω then 8 else 4) t := by
    intro t ω
    rw [hX, if_pos rfl]
  have hX2 : ∀ t ω, X 2 t ω = (Ioo (2 : ℝ) 3).indicator (fun _ => if ω then 0 else 8) t := by
    intro t ω
    rw [hX, if_neg (by norm_num), if_pos rfl]
  have hX3 : ∀ n, 3 ≤ n → ∀ t, X n t = 0 := by
    intro n hn t
    funext ω
    rw [hX, if_neg (by omega), if_neg (by omega)]
    rfl
  have ht1 : ∀ ω, OMA.S_mo_469677.total X 1 ω = if ω then 8 else 4 := by
    intro ω
    unfold OMA.S_mo_469677.total
    simp only [hX1]
    exact OMA.C469677.lint 1 2 _ le_rfl (by norm_num)
  have ht2 : ∀ ω, OMA.S_mo_469677.total X 2 ω = if ω then 0 else 8 := by
    intro ω
    unfold OMA.S_mo_469677.total
    simp only [hX2]
    exact OMA.C469677.lint 2 3 _ (by norm_num) (by norm_num)
  have hc1 : ∀ t ω, condLExp (F (((1 : ℕ) : ℝ) / t)) P (X (1 + 1) t) ω =
      (Ioo (2 : ℝ) 3).indicator (fun _ => 4) t := by
    intro t ω
    by_cases ht : t ∈ Ioo (2 : ℝ) 3
    · have hb : F (((1 : ℕ) : ℝ) / t) = ⊥ := by
        apply hF2
        rw [Nat.cast_one, div_lt_iff₀ (by linarith [ht.1])]
        linarith [ht.1]
      rw [hb, condLExp_bot, Set.indicator_of_mem ht]
      show ∫⁻ ω', X 2 t ω' ∂P = 4
      rw [hPint, hX2, hX2, Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      simp only [Bool.false_eq_true, if_true, if_false, mul_zero, zero_add]
      rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num, OMA.C469677.half_mul]
    · have h0 : X (1 + 1) t = 0 := by
        funext ω'
        show X 2 t ω' = 0
        rw [hX2, Set.indicator_of_notMem ht]
      rw [h0, condLExp_zero, Set.indicator_of_notMem ht]
      rfl
  have hc2 : ∀ n : ℕ, 2 ≤ n → ∀ t ω, condLExp (F ((n : ℝ) / t)) P (X (n + 1) t) ω = 0 := by
    intro n hn t ω
    rw [hX3 (n + 1) (by omega) t, condLExp_zero]
    rfl
  have H1 : ∀ (n : ℕ) (_ : 1 ≤ n), ∀ t ≥ (1 : ℝ), ∀ ω, X n t ω ≠ ⊤ := by
    intro n _ t _ ω
    rw [hX]
    split_ifs <;> simp only [Set.indicator_apply, ne_eq] <;> (try split_ifs) <;> simp
  have H2 : ∀ (n : ℕ) (_ : 1 ≤ n), ∀ t ≥ (1 : ℝ), Measurable[F ((n : ℝ) / t)] (X n t) := by
    intro n hn t ht
    by_cases hs : (1 : ℝ) / 2 ≤ n / t
    · rw [hF1 _ hs]
      exact measurable_from_top
    · have hc : X n t = fun _ => 0 := by
        funext ω
        show X n t ω = (0 : ℝ≥0∞)
        by_cases h1 : n = 1
        · subst h1
          rw [hX1]
          apply Set.indicator_of_notMem
          intro hm
          apply hs
          rw [Nat.cast_one, le_div_iff₀ (by linarith [hm.1])]
          linarith [hm.2]
        by_cases h2 : n = 2
        · subst h2
          rw [hX2]
          apply Set.indicator_of_notMem
          intro hm
          apply hs
          rw [Nat.cast_ofNat, le_div_iff₀ (by linarith [hm.1])]
          linarith [hm.2]
        rw [hX, if_neg h1, if_neg h2]
      rw [hc]
      exact measurable_const
  have H3 : ∀ (n : ℕ) (_ : 1 ≤ n), ∀ ω,
      AEMeasurable (fun t => X n t ω) (volume.restrict (Ici 1)) := by
    intro n _ ω
    apply Measurable.aemeasurable
    by_cases h1 : n = 1
    · subst h1
      simp only [hX1]
      exact Measurable.indicator measurable_const measurableSet_Ioo
    by_cases h2 : n = 2
    · subst h2
      simp only [hX2]
      exact Measurable.indicator measurable_const measurableSet_Ioo
    have hc : (fun t => X n t ω) = fun _ => 0 :=
      funext fun t => by rw [hX, if_neg h1, if_neg h2]
    rw [hc]
    exact measurable_const
  have H4 : ∀ (n : ℕ) (_ : 1 ≤ n), ∀ ω, AEMeasurable
      (fun t : ℝ => (condLExp (F ((n : ℝ) / t)) P (X (n+1) t)) ω) (volume.restrict (Ici 1)) := by
    intro n hn ω
    apply Measurable.aemeasurable
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · obtain rfl : n = 1 := by omega
      rw [show (fun t : ℝ => condLExp (F (((1 : ℕ) : ℝ) / t)) P (X (1 + 1) t) ω) =
        (Ioo (2 : ℝ) 3).indicator (fun _ => 4) from funext fun t => hc1 t ω]
      exact Measurable.indicator measurable_const measurableSet_Ioo
    · rw [show (fun t : ℝ => condLExp (F ((n : ℝ) / t)) P (X (n + 1) t) ω) = fun _ => 0 from
        funext fun t => hc2 n hn2 t ω]
      exact measurable_const
  have H5 : ∀ (n : ℕ) (_ : 1 ≤ n), ∀ᵐ ω ∂P,
      (∫⁻ t in Ici (1 : ℝ), (condLExp (F ((n : ℝ) / t)) P (X (n+1) t)) ω) ≤
        OMA.S_mo_469677.total X n ω := by
    intro n hn
    refine ae_of_all _ fun ω => ?_
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · obtain rfl : n = 1 := by omega
      rw [show (fun t : ℝ => condLExp (F (((1 : ℕ) : ℝ) / t)) P (X (1 + 1) t) ω) =
        (Ioo (2 : ℝ) 3).indicator (fun _ => 4) from funext fun t => hc1 t ω]
      rw [OMA.C469677.lint 2 3 _ (by norm_num) (by norm_num), ht1]
      cases ω <;> norm_num
    · rw [show (fun t : ℝ => condLExp (F ((n : ℝ) / t)) P (X (n + 1) t) ω) = fun _ => 0 from
        funext fun t => hc2 n hn2 t ω]
      simp
  have key := h Bool P F X H1 H2 H3 H4 H5 7 (by norm_num) 2 le_rfl
  have hset : {ω | ∃ n ∈ Set.Icc 1 2, ((7 : ℝ≥0) : ℝ≥0∞) < OMA.S_mo_469677.total X n ω} =
      Set.univ := by
    ext ω
    simp only [Set.mem_univ, iff_true]
    cases ω
    · refine ⟨2, ⟨by norm_num, le_rfl⟩, ?_⟩
      rw [ht2]
      norm_num
    · refine ⟨1, ⟨le_rfl, by norm_num⟩, ?_⟩
      rw [ht1]
      norm_num
  rw [hset, measure_univ, mul_one, hPint, ht1, ht1] at key
  simp only [if_true, Bool.false_eq_true, if_false] at key
  rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    OMA.C469677.half_mul, OMA.C469677.half_mul] at key
  norm_num at key
