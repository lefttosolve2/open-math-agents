import OMAStatements.S_mo_138279
import Mathlib

open Filter Topology

theorem OMA.aux_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (fun q : unitInterval × E => (max 0 (1 - (q.1 : ℝ) / ‖q.2‖)) • q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t0, v0⟩
  by_cases hv : v0 = 0
  · subst hv
    have key : Tendsto (fun q : unitInterval × E => (max 0 (1 - (q.1 : ℝ) / ‖q.2‖)) • q.2)
        (𝓝 (t0, (0 : E))) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun q : unitInterval × E => ‖q.2‖) (fun q => ?_) ?_
      · rw [norm_smul]
        have h1 : ‖max 0 (1 - (q.1 : ℝ) / ‖q.2‖)‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
          apply max_le zero_le_one
          have : 0 ≤ (q.1 : ℝ) / ‖q.2‖ := div_nonneg q.1.2.1 (norm_nonneg _)
          linarith
        calc ‖max 0 (1 - (q.1 : ℝ) / ‖q.2‖)‖ * ‖q.2‖ ≤ 1 * ‖q.2‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = ‖q.2‖ := one_mul _
      · have h2 : Tendsto (fun q : unitInterval × E => ‖q.2‖) (𝓝 (t0, (0 : E)))
            (𝓝 ‖(0 : E)‖) := (continuous_snd.norm).continuousAt
        rwa [norm_zero] at h2
    have hval : (max 0 (1 - (t0 : ℝ) / ‖(0 : E)‖)) • (0 : E) = 0 := smul_zero _
    show Tendsto _ _ (𝓝 ((max 0 (1 - (t0 : ℝ) / ‖(0 : E)‖)) • (0 : E)))
    rw [hval]
    exact key
  · have hne : ‖v0‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have h1 : ContinuousAt (fun q : unitInterval × E => (q.1 : ℝ) / ‖q.2‖) (t0, v0) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hne
    have h2 : ContinuousAt (fun q : unitInterval × E => max 0 (1 - (q.1 : ℝ) / ‖q.2‖))
        (t0, v0) := continuousAt_const.max (continuousAt_const.sub h1)
    exact h2.smul continuousAt_snd

theorem OMA.solution : type_of% @OMA.S_mo_138279.main := by
  intro X E _ _ _ _ _ s e hstar Z _ f p hf hp hp0
  set b0 : E := (e OnePoint.infty).val with hb0
  let v : OnePoint X → E := fun y => (e y).val - b0
  have hv : Continuous v := (continuous_subtype_val.comp e.continuous).sub continuous_const
  have hvinf : v OnePoint.infty = 0 := sub_self _
  let c : unitInterval × OnePoint X → ℝ := fun q => max 0 (1 - (q.1 : ℝ) / ‖v q.2‖)
  have hc0 : ∀ q, 0 ≤ c q := fun q => le_max_left _ _
  have hc1 : ∀ q, c q ≤ 1 := fun q => by
    apply max_le zero_le_one
    have : 0 ≤ (q.1 : ℝ) / ‖v q.2‖ := div_nonneg q.1.2.1 (norm_nonneg _)
    linarith
  have hmem : ∀ q : unitInterval × OnePoint X, b0 + c q • v q.2 ∈ s := fun q =>
    hstar.add_smul_sub_mem (e q.2).2 (hc0 q) (hc1 q)
  have hG : Continuous (fun q : unitInterval × OnePoint X => b0 + c q • v q.2) := by
    have h1 : Continuous (fun q : unitInterval × OnePoint X =>
        ((q.1, v q.2) : unitInterval × E)) := continuous_fst.prodMk (hv.comp continuous_snd)
    exact continuous_const.add (OMA.aux_cont.comp h1)
  let g : unitInterval × OnePoint X → OnePoint X :=
    fun q => e.symm ⟨b0 + c q • v q.2, hmem q⟩
  have hg : Continuous g := e.symm.continuous.comp (hG.subtype_mk hmem)
  have heg : ∀ q, e (g q) = ⟨b0 + c q • v q.2, hmem q⟩ := fun q => e.apply_symm_apply _
  have hginf : ∀ q : unitInterval × OnePoint X, c q • v q.2 = 0 → g q = OnePoint.infty := by
    intro q hq
    apply e.injective
    apply Subtype.ext
    rw [heg q]
    show b0 + c q • v q.2 = b0
    rw [hq, add_zero]
  have hn : Continuous (fun q : unitInterval × OnePoint X => ‖v q.2‖) :=
    (hv.comp continuous_snd).norm
  have ht : Continuous (fun q : unitInterval × OnePoint X => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hF1 : Continuous (fun q : unitInterval × OnePoint X => f (g q)) := hf.comp hg
  have hF2 : Continuous (fun q : unitInterval × OnePoint X =>
      p (Set.projIcc 0 1 zero_le_one ((q.1 : ℝ) - ‖v q.2‖))) :=
    hp.comp (continuous_projIcc.comp (ht.sub hn))
  refine ⟨fun q => if (q.1 : ℝ) ≤ ‖v q.2‖ then f (g q)
    else p (Set.projIcc 0 1 zero_le_one ((q.1 : ℝ) - ‖v q.2‖)), ?_, ?_, ?_⟩
  · refine Continuous.if_le hF1 hF2 ht hn ?_
    intro q hq
    have h1 : c q • v q.2 = 0 := by
      by_cases h0 : ‖v q.2‖ = 0
      · rw [norm_eq_zero.1 h0, smul_zero]
      · have hcq : c q = 0 := by
          show max 0 (1 - (q.1 : ℝ) / ‖v q.2‖) = 0
          rw [hq, div_self h0, sub_self, max_self]
        rw [hcq, zero_smul]
    show f (g q) = p (Set.projIcc 0 1 zero_le_one ((q.1 : ℝ) - ‖v q.2‖))
    rw [hginf q h1, hq, sub_self, ← hp0]
    congr 1
    exact (Set.projIcc_left zero_le_one).symm
  · intro y
    have h0 : ((0 : unitInterval) : ℝ) ≤ ‖v y‖ := by
      rw [Set.Icc.coe_zero]; exact norm_nonneg _
    show (if ((0 : unitInterval) : ℝ) ≤ ‖v y‖ then f (g (0, y))
      else p (Set.projIcc 0 1 zero_le_one (((0 : unitInterval) : ℝ) - ‖v y‖))) = f y
    rw [if_pos h0]
    congr 1
    apply e.injective
    apply Subtype.ext
    rw [heg (0, y)]
    have hc : c (0, y) = 1 := by
      show max 0 (1 - ((0 : unitInterval) : ℝ) / ‖v y‖) = 1
      rw [Set.Icc.coe_zero, zero_div, sub_zero, max_eq_right zero_le_one]
    show b0 + c (0, y) • v y = (e y).val
    rw [hc, one_smul]
    show b0 + ((e y).val - b0) = (e y).val
    abel
  · intro t
    show (if (t : ℝ) ≤ ‖v OnePoint.infty‖ then f (g (t, OnePoint.infty))
      else p (Set.projIcc 0 1 zero_le_one ((t : ℝ) - ‖v OnePoint.infty‖))) = p t
    rw [hvinf, norm_zero, sub_zero]
    split_ifs with h
    · have ht0 : t = 0 := Subtype.ext (le_antisymm h t.2.1)
      have h1 : c (t, OnePoint.infty) • v (t, OnePoint.infty).2 = 0 := by
        show c (t, OnePoint.infty) • v OnePoint.infty = 0
        rw [hvinf, smul_zero]
      rw [hginf (t, OnePoint.infty) h1, ht0, hp0]
    · rw [Set.projIcc_val]
