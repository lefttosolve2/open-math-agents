import OMAStatements.S_mo_413303
import Mathlib

theorem key413303 {K c s : ℝ} (hK : 0 < K) (hc : 0 < c) (hs : s ≤ -1) :
    ∫⁻ z in Set.Ioo 0 c, ENNReal.ofReal ((z*K)^s) = ⊤ := by
  by_contra hne
  have hint : MeasureTheory.IntegrableOn (fun z : ℝ => (z*K)^s) (Set.Ioo 0 c) := by
    rw [MeasureTheory.IntegrableOn, ← MeasureTheory.lintegral_ofReal_ne_top_iff_integrable]
    · exact hne
    · exact ((measurable_id.mul_const K).pow_const s).aestronglyMeasurable
    · exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).2
        (Filter.Eventually.of_forall fun z hz => Real.rpow_nonneg (mul_nonneg hz.1.le hK.le) _)
  have h2 : MeasureTheory.IntegrableOn (fun z : ℝ => z^s) (Set.Ioo 0 c) := by
    have h3 : MeasureTheory.IntegrableOn (fun z : ℝ => K^(-s) * (z*K)^s) (Set.Ioo 0 c) :=
      hint.const_mul _
    refine h3.congr_fun (fun z hz => ?_) measurableSet_Ioo
    simp only
    rw [Real.mul_rpow hz.1.le hK.le, mul_comm (z^s), ← mul_assoc, ← Real.rpow_add hK,
      neg_add_cancel, Real.rpow_zero, one_mul]
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hc).1 h2
  linarith

theorem part413303 (n : ℕ) (hn : 48 < n) (B : ℝ) (hB : 1 ≤ B) (q : ℕ) (hq : 1 ≤ q) :
    ∫⁻ z in Set.Icc (-(1 / (q * B ^ 2))) (1 / (q * B ^ 2)), OMA.S_mo_413303.integrand n B z = ⊤ := by
  have hs : -(n : ℝ) / 24 ≤ -1 := by
    have : (48:ℝ) < n := by exact_mod_cast hn
    linarith
  have hB4 : 0 < B ^ 4 := by positivity
  have ha : 0 < 1 / ((q:ℝ) * B ^ 2) := by
    have : (1:ℝ) ≤ q := by exact_mod_cast hq
    positivity
  set a := 1 / ((q:ℝ) * B ^ 2)
  have hc : 0 < min a (1 / B ^ 4) := lt_min ha (by positivity)
  apply eq_top_iff.2
  calc (⊤ : ENNReal) = ∫⁻ z in Set.Ioo 0 (min a (1 / B ^ 4)), ENNReal.ofReal ((z*B^4)^(-(n : ℝ) / 24)) :=
        (key413303 hB4 hc hs).symm
    _ ≤ ∫⁻ z in Set.Ioo 0 (min a (1 / B ^ 4)), OMA.S_mo_413303.integrand n B z := by
        apply MeasureTheory.setLIntegral_mono' measurableSet_Ioo
        intro z hz
        apply le_of_eq
        unfold OMA.S_mo_413303.integrand
        have h1 : z < 1 / B ^ 4 := lt_of_lt_of_le hz.2 (min_le_right _ _)
        have h2 : z * B ^ 4 ≤ 1 := by
          rw [lt_div_iff₀ hB4] at h1
          exact h1.le
        rw [abs_of_pos hz.1, min_eq_right h2]
    _ ≤ _ := by
        apply MeasureTheory.lintegral_mono_set
        intro z hz
        exact ⟨by linarith [hz.1], le_trans hz.2.le (min_le_left _ _)⟩

theorem OMA.solution : type_of% @OMA.S_mo_413303.main := by
  intro n hn B hB
  refine ⟨fun q hq => part413303 n hn B hB q hq, ?_⟩
  have h1 : (1:ℕ) ∈ Finset.Icc 1 ⌊B ^ 2⌋₊ := by
    rw [Finset.mem_Icc]
    refine ⟨le_refl _, ?_⟩
    apply Nat.le_floor
    simp only [Nat.cast_one]
    nlinarith
  apply eq_top_iff.2
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => bot_le) h1)
  rw [part413303 n hn B hB 1 (le_refl _)]
  simp
