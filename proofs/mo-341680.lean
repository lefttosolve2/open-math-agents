import OMAStatements.S_mo_341680
import Mathlib

namespace OMA_mo_341680

open OMA.S_mo_341680 MeasureTheory ProbabilityTheory
open scoped ENNReal

private lemma gap_le_max (a b : ℕ) : gap a b ≤ max a b := by
  unfold gap; omega

private lemma maxGapLaw_support_le :
    ∀ (n a b r : ℕ), max a b < r → maxGapLaw n a b r = 0
  | 0, a, b, r, hr => by
    simp only [maxGapLaw, PMF.pure_apply]
    split_ifs with h
    · omega
    · rfl
  | n + 1, a, b, r, hr => by
    simp only [maxGapLaw, PMF.bind_apply, PMF.map_apply]
    rw [ENNReal.tsum_eq_zero]
    intro ij
    have h1 : gap ij.1 ij.2 ≤ max a b := by
      have hi : ij.1.val ≤ a := Nat.le_of_lt_succ ij.1.isLt
      have hj : ij.2.val ≤ b := Nat.le_of_lt_succ ij.2.isLt
      unfold gap; omega
    have h2 : max ij.1.val ij.2.val ≤ max a b := by
      have hi : ij.1.val ≤ a := Nat.le_of_lt_succ ij.1.isLt
      have hj : ij.2.val ≤ b := Nat.le_of_lt_succ ij.2.isLt
      omega
    apply mul_eq_zero_of_right
    rw [ENNReal.tsum_eq_zero]
    intro x
    split_ifs with hrx
    · have hxr : max ij.1.val ij.2.val < x := by omega
      exact maxGapLaw_support_le n ij.1 ij.2 x hxr
    · rfl

private lemma maxGapLaw_zero_pos :
    ∀ (n a b : ℕ), 0 < maxGapLaw n a b 0
  | 0, _, _ => by simp [maxGapLaw]
  | n + 1, a, b => by
    simp only [maxGapLaw, PMF.bind_apply, PMF.map_apply]
    let z : Fin (a + 1) × Fin (b + 1) := (⟨0, Nat.zero_lt_succ a⟩, ⟨0, Nat.zero_lt_succ b⟩)
    have hgap0 : gap z.1 z.2 = 0 := by simp [z, gap]
    have hinner : maxGapLaw n 0 0 0 ≤
        ∑' x : ℕ, if (0 : ℕ) = max (gap z.1 z.2) x then maxGapLaw n z.1 z.2 x else 0 := by
      have h0 := ENNReal.le_tsum (f := fun x : ℕ =>
        if (0 : ℕ) = max (gap z.1 z.2) x then maxGapLaw n z.1 z.2 x else 0) 0
      simpa [z, hgap0] using h0
    have hunif_pos : 0 < (PMF.uniformOfFintype (Fin (a + 1) × Fin (b + 1))) z := by
      rw [PMF.uniformOfFintype_apply]
      rw [ENNReal.inv_pos]
      exact ENNReal.natCast_ne_top _
    have hprod_pos : 0 < (PMF.uniformOfFintype (Fin (a + 1) × Fin (b + 1))) z *
        maxGapLaw n 0 0 0 :=
      ENNReal.mul_pos (ne_of_gt hunif_pos) (ne_of_gt (maxGapLaw_zero_pos n 0 0))
    refine lt_of_lt_of_le hprod_pos (le_trans ?_ (ENNReal.le_tsum z))
    convert mul_le_mul' le_rfl hinner using 2
    congr 1; ext x; split_ifs <;> rfl

private lemma set_extendedLog_le (z : ℝ) :
    {r : ℕ | extendedLog r ≤ (z : EReal)} = Set.Iic ⌊Real.exp z⌋₊ := by
  ext r
  simp only [Set.mem_setOf_eq, Set.mem_Iic, extendedLog]
  by_cases hr : r = 0
  · subst hr; simp
  · rw [if_neg hr, EReal.coe_le_coe_iff]
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    rw [Real.log_le_iff_le_exp hr_pos, Nat.le_floor_iff (le_of_lt (Real.exp_pos z))]

end OMA_mo_341680

theorem OMA.solution : type_of% @OMA.S_mo_341680.main := by
  intro n a b t
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: `gapCDF 0 a b t = 1`
    unfold OMA.S_mo_341680.gapCDF OMA.S_mo_341680.maxGapLaw
    rw [PMF.toMeasure_pure_apply _ _ measurableSet_Iic]
    simp
  · -- Part 2: `gapCDF (n + 1) a b t` recursion
    unfold OMA.S_mo_341680.gapCDF
    change (OMA.S_mo_341680.maxGapLaw (n + 1) a b).toMeasure (Set.Iic t) = _
    conv_lhs => unfold OMA.S_mo_341680.maxGapLaw
    rw [PMF.toMeasure_bind_apply _ _ _ measurableSet_Iic]
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_mul]
    congr 1
    rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) measurableSet_Iic]
    by_cases hgap : OMA.S_mo_341680.gap ij.1 ij.2 ≤ t
    · rw [if_pos hgap]
      have hpre : (max (OMA.S_mo_341680.gap ij.1 ij.2)) ⁻¹' Set.Iic t = Set.Iic t := by
        ext r; simp [hgap]
      rw [hpre]
    · rw [if_neg hgap]
      have hpre : (max (OMA.S_mo_341680.gap ij.1 ij.2)) ⁻¹' Set.Iic t = ∅ := by
        ext r
        simp only [Set.mem_preimage, Set.mem_Iic, max_le_iff, Set.mem_empty_iff_false, iff_false]
        intro h; exact hgap h.1
      rw [hpre, MeasureTheory.measure_empty]
  · -- Part 3: CDF of `extendedLog`
    intro z
    rw [OMA_mo_341680.set_extendedLog_le z]
    rfl
  · -- Part 4: `pos < ⊤` and `(pos : EReal) - (neg : EReal) = ⊥`
    dsimp only
    set μ := (OMA.S_mo_341680.maxGapLaw (n + 1) a b).toMeasure
    set pos := ∫⁻ r, (OMA.S_mo_341680.extendedLog r).toENNReal ∂μ
    set neg := ∫⁻ r, (-OMA.S_mo_341680.extendedLog r).toENNReal ∂μ
    have hpos_lt : pos < ⊤ := by
      let C : ENNReal := ENNReal.ofReal (Real.log ((max a b : ℝ) + 1))
      have hle : pos ≤ ∫⁻ _r, C ∂μ := by
        change (∫⁻ r, (OMA.S_mo_341680.extendedLog r).toENNReal ∂μ) ≤ ∫⁻ _r, C ∂μ
        rw [MeasureTheory.lintegral_countable', MeasureTheory.lintegral_countable']
        refine ENNReal.tsum_le_tsum fun r => ?_
        by_cases hr : r ≤ max a b
        · gcongr
          unfold OMA.S_mo_341680.extendedLog
          split_ifs with hr0
          · simp
          · change ENNReal.ofReal (Real.log ↑r) ≤ C
            apply ENNReal.ofReal_le_ofReal
            apply Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0))
            have : (r : ℝ) ≤ max (a : ℝ) (b : ℝ) := by
              calc (r : ℝ) ≤ ((max a b : ℕ) : ℝ) := by exact_mod_cast hr
                _ = max (a : ℝ) (b : ℝ) := Nat.cast_max a b
            linarith
        · have hzero : μ {r} = 0 := by
            rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
            exact OMA_mo_341680.maxGapLaw_support_le (n + 1) a b r (Nat.lt_of_not_le hr)
          simp [hzero]
      have hconst : ∫⁻ _r, C ∂μ = C := by
        rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
      rw [hconst] at hle
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    have hneg_top : neg = ⊤ := by
      rw [eq_top_iff]
      calc (⊤ : ENNReal)
          = (-OMA.S_mo_341680.extendedLog 0).toENNReal * μ {0} := by
            have hμ0 : μ {0} ≠ 0 := by
              rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
              exact ne_of_gt (OMA_mo_341680.maxGapLaw_zero_pos (n + 1) a b)
            simp [OMA.S_mo_341680.extendedLog, ENNReal.top_mul hμ0]
        _ ≤ ∫⁻ r, (-OMA.S_mo_341680.extendedLog r).toENNReal ∂μ := by
            rw [MeasureTheory.lintegral_countable']
            exact ENNReal.le_tsum 0
    refine ⟨hpos_lt, ?_⟩
    rw [hneg_top]
    have hpos_ne : pos ≠ ⊤ := ne_of_lt hpos_lt
    rw [show ((⊤ : ENNReal) : EReal) = ⊤ from rfl]
    rw [sub_eq_add_neg, EReal.neg_top]
    exact EReal.add_bot _
