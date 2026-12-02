import OMAStatements.S_mo_489163

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_489163.main := by
  intro Ω _ μ _ X Y a b ha hb hnon hdist hab
  let P : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (1 - Real.exp (-r))
  have hP : Measurable P := by
    exact ENNReal.measurable_ofReal.comp (by fun_prop : Measurable (fun r : ℝ => 1 - Real.exp (-r)))
  have hmono : Monotone P := by
    intro r s h
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h)) 1)
  have hinj : StrictMonoOn P (Set.Ici 0) := by
    intro r hr s hs hrs
    apply (ENNReal.ofReal_lt_ofReal_iff ?_).mpr
    · exact sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg hrs)) 1
    · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hr.trans_lt hrs)))
  let L := fun ω => a * X ω + b * Y ω
  let M := fun ω => max (X ω) (Y ω)
  have horder : ∀ᵐ ω ∂μ, 0 ≤ L ω ∧ L ω ≤ M ω := by
    filter_upwards [hnon] with ω hω
    refine ⟨add_nonneg (mul_nonneg ha.le hω.1) (mul_nonneg hb.le hω.2), ?_⟩
    calc
      L ω ≤ a * M ω + b * M ω :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le)
      _ = (a + b) * M ω := by ring
      _ ≤ M ω := by
        have hm : 0 ≤ M ω := hω.1.trans (le_max_left _ _)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hab hm
  have hdist' : IdentDistrib (P ∘ M) (P ∘ L) μ μ := hdist.comp hP
  have hfin : (∫⁻ ω, P (L ω) ∂μ) ≠ ∞ := by
    have hle : (∫⁻ ω, P (L ω) ∂μ) ≤ 1 := by
      calc
        _ ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun ω => by
          simpa only [ENNReal.ofReal_one] using
            ENNReal.ofReal_le_ofReal (sub_le_self (1 : ℝ) (Real.exp_nonneg _))
        _ = 1 := by simp
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have heq' : P ∘ L =ᵐ[μ] P ∘ M :=
    ae_eq_of_ae_le_of_lintegral_le (horder.mono fun ω h => hmono h.2)
      hfin hdist'.aemeasurable_fst hdist'.lintegral_eq.le
  have heq : L =ᵐ[μ] M := by
    filter_upwards [horder, heq'] with ω hω heω
    exact hinj.injOn hω.1 (hω.1.trans hω.2) heω
  have hXY : X =ᵐ[μ] Y := by
    filter_upwards [heq, hnon] with ω he hpos
    change a * X ω + b * Y ω = max (X ω) (Y ω) at he
    rcases lt_trichotomy (X ω) (Y ω) with hlt | heq | hgt
    · rw [max_eq_right hlt.le] at he
      nlinarith only [he, mul_pos ha (sub_pos.mpr hlt), mul_nonneg (sub_nonneg.mpr hab) hpos.2]
    · exact heq
    · rw [max_eq_left hgt.le] at he
      nlinarith only [he, mul_pos hb (sub_pos.mpr hgt), mul_nonneg (sub_nonneg.mpr hab) hpos.1]
  refine ⟨hXY, fun hlt => ?_⟩
  filter_upwards [hXY, heq, hnon] with ω hXYω he hpos
  change a * X ω + b * Y ω = max (X ω) (Y ω) at he
  rw [← hXYω, max_self, ← add_mul] at he
  change X ω = 0
  by_contra hn
  have hpos' : 0 < X ω := lt_of_le_of_ne hpos.1 (Ne.symm hn)
  nlinarith only [he, mul_pos (sub_pos.mpr hlt) hpos']
