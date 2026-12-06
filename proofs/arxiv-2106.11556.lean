import OMAStatements.S_arxiv_2106_11556
import Mathlib

/-!
# Comparison of interval integral inequalities (arXiv:2106.11556)

Fixes `0 < s < t < T` and `ε > 0`, and considers the set `S ⊆ [s, t]` of endpoints `u` where
`y u - y s ≤ (a + ε) * (u - s) + ∫ x in s..u, μ (y x)`. Completeness (`u₀ = sSup S`) forces
`u₀ ∈ S`, and choosing `p ≥ 2` with `F p (y u₀) ≤ μ (y u₀)` extends `S` past `u₀` whenever
`u₀ < t` by continuity. Letting `ε → 0⁺` and `s → 0⁺` yields the bound on `[0, t]`.
-/

open Set MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11556.main := by
  intro T a ha y μ F hy hy₀ hym hF hF₀ hFm hμ hμ₀ hinc henv t ht0 htT
  have hg_cont : ContinuousOn (fun x => μ (y x)) (Icc 0 T) :=
    hμ.comp hy (fun x hx => hy₀ x hx)
  have hg_int : ∀ u v, u ∈ Icc 0 T → v ∈ Icc 0 T →
      IntervalIntegrable (fun x => μ (y x)) volume u v := by
    intro u v hu hv
    exact (hg_cont.mono (Set.uIcc_subset_Icc hu hv)).intervalIntegrable
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hC_nn : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 ⟨le_rfl, ht0.le.trans htT.le⟩)
  have hint_lip : ∀ u v, u ∈ Icc 0 T → v ∈ Icc 0 T →
      |∫ x in u..v, μ (y x)| ≤ C * |v - u| := by
    intro u v hu hv
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro x hx
    exact hC x (Set.Ioc_subset_Icc_self.trans (Set.uIcc_subset_Icc hu hv) hx)
  have hst : ∀ s : ℝ, 0 < s → s < t →
      y t - y s ≤ a * (t - s) + ∫ x in s..t, μ (y x) := by
    intro s hs0 hst_lt
    have hsT : s ≤ T := hst_lt.le.trans htT.le
    have hε : ∀ ε : ℝ, 0 < ε →
        y t - y s ≤ (a + ε) * (t - s) + ∫ x in s..t, μ (y x) := by
      intro ε hε_pos
      let S : Set ℝ :=
        {u ∈ Icc s t | y u - y s ≤ (a + ε) * (u - s) + ∫ x in s..u, μ (y x)}
      have hsS : s ∈ S := by
        refine ⟨⟨le_rfl, hst_lt.le⟩, ?_⟩
        simp
      have hS_bdd : BddAbove S := ⟨t, fun u hu => hu.1.2⟩
      let u₀ : ℝ := sSup S
      have hu₀_Icc : u₀ ∈ Icc s t := ⟨le_csSup hS_bdd hsS, csSup_le ⟨s, hsS⟩ fun u hu => hu.1.2⟩
      have hu₀_IccT : u₀ ∈ Icc 0 T := ⟨hs0.le.trans hu₀_Icc.1, hu₀_Icc.2.trans htT.le⟩
      have hu₀_mem : u₀ ∈ S := by
        refine ⟨hu₀_Icc, ?_⟩
        refine le_of_forall_pos_le_add fun η hη => ?_
        have hy_cont : ContinuousWithinAt y (Icc 0 T) u₀ := hy u₀ hu₀_IccT
        obtain ⟨δ, hδ, hδ_ball⟩ :=
          Metric.continuousWithinAt_iff.mp hy_cont (η / 2) (half_pos hη)
        rcases eq_or_lt_of_le hu₀_Icc.1 with hsu | hsu
        · rw [← hsu]; simp; linarith
        · let m := max s (u₀ - min (δ / 2) (η / (2 * (a + ε + C + 1))))
          have hm_lt : m < u₀ := by
            refine max_lt hsu ?_
            have hmin_pos : 0 < min (δ / 2) (η / (2 * (a + ε + C + 1))) := by positivity
            linarith
          obtain ⟨u, huS, hmu⟩ := exists_lt_of_lt_csSup ⟨s, hsS⟩ hm_lt
          have hu_le : u ≤ u₀ := le_csSup hS_bdd huS
          have hu_IccT : u ∈ Icc 0 T := ⟨hs0.le.trans huS.1.1, huS.1.2.trans htT.le⟩
          have hdist : dist u u₀ < δ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu_le)]
            have : u₀ - min (δ / 2) (η / (2 * (a + ε + C + 1))) < u :=
              lt_of_le_of_lt (le_max_right _ _) hmu
            have : u₀ - u < min (δ / 2) (η / (2 * (a + ε + C + 1))) := by linarith
            linarith [min_le_left (δ / 2) (η / (2 * (a + ε + C + 1)))]
          have hy_diff : y u₀ - y u < η / 2 := by
            have := hδ_ball hu_IccT hdist
            rw [Real.dist_eq] at this
            exact lt_of_le_of_lt (le_abs_self _) (by linarith [abs_sub_comm (y u) (y u₀)])
          have hint_diff : (∫ x in s..u, μ (y x)) - (∫ x in s..u₀, μ (y x)) ≤ C * (u₀ - u) := by
            have hadj := intervalIntegral.integral_add_adjacent_intervals
              (hg_int s u ⟨hs0.le, hsT⟩ hu_IccT) (hg_int u u₀ hu_IccT hu₀_IccT)
            have hlip := hint_lip u u₀ hu_IccT hu₀_IccT
            rw [abs_of_nonneg (sub_nonneg.mpr hu_le)] at hlip
            have hneg : -(∫ x in u..u₀, μ (y x)) ≤ |∫ x in u..u₀, μ (y x)| := neg_le_abs _
            linarith
          have hgap : u₀ - u < η / (2 * (a + ε + C + 1)) := by
            have : u₀ - min (δ / 2) (η / (2 * (a + ε + C + 1))) < u :=
              lt_of_le_of_lt (le_max_right _ _) hmu
            linarith [min_le_right (δ / 2) (η / (2 * (a + ε + C + 1)))]
          have hlin : (a + ε) * (u₀ - u) + C * (u₀ - u) ≤ η / 2 := by
            have h1 : 0 ≤ a + ε + C := by linarith
            have h2 : (a + ε + C) * (u₀ - u) ≤ (a + ε + C) * (η / (2 * (a + ε + C + 1))) :=
              mul_le_mul_of_nonneg_left hgap.le h1
            have hpos_den : 0 < 2 * (a + ε + C + 1) := by linarith
            have h3 : (a + ε + C) * (η / (2 * (a + ε + C + 1))) ≤ η / 2 := by
              rw [mul_div_assoc', div_le_div_iff₀ hpos_den (by norm_num)]
              nlinarith
            linarith
          have hu_ineq := huS.2
          have hmul_nn : 0 ≤ (a + ε) * (u₀ - u) := mul_nonneg (by linarith) (sub_nonneg.mpr hu_le)
          have hmul_sub : (a + ε) * (u₀ - s) - (a + ε) * (u - s) = (a + ε) * (u₀ - u) := by ring
          linarith
      by_cases hlt : u₀ = t
      · rw [← hlt]
        exact hu₀_mem.2
      have hu₀_lt_t : u₀ < t := lt_of_le_of_ne hu₀_Icc.2 hlt
      obtain ⟨p, hp2, hp_le⟩ := henv (y u₀) (hy₀ u₀ hu₀_IccT)
      have hFp_cont : ContinuousOn (fun x => F p (y x)) (Icc 0 T) := by
        have h1 : ContinuousOn (fun z : ℝ => F p z) (Ici 0) :=
          hF.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz => ⟨hp2, hz⟩
        exact h1.comp hy (fun x hx => hy₀ x hx)
      have hdiff_cont : ContinuousWithinAt (fun x => F p (y x) - μ (y x)) (Icc 0 T) u₀ :=
        (hFp_cont u₀ hu₀_IccT).sub (hg_cont u₀ hu₀_IccT)
      obtain ⟨δ, hδ, hδ_ball⟩ :=
        Metric.continuousWithinAt_iff.mp hdiff_cont ε hε_pos
      let u₁ : ℝ := min t (u₀ + δ / 2)
      have hu₀_lt_u₁ : u₀ < u₁ := lt_min hu₀_lt_t (by linarith)
      have hu₁_le_t : u₁ ≤ t := min_le_left _ _
      have hu₁_lt_T : u₁ < T := hu₁_le_t.trans_lt htT
      have hu₀_pos : 0 < u₀ := hs0.trans_le hu₀_Icc.1
      have hstep := hinc u₀ u₁ hu₀_pos hu₀_lt_u₁ hu₁_lt_T p hp2
      have hI_u₀u₁ : Icc u₀ u₁ ⊆ Icc 0 T :=
        Set.Icc_subset_Icc hu₀_pos.le hu₁_lt_T.le
      have hF_int : IntervalIntegrable (fun x => F p (y x)) volume u₀ u₁ :=
        (hFp_cont.mono hI_u₀u₁).intervalIntegrable_of_Icc hu₀_lt_u₁.le
      have hμ_add_int : IntervalIntegrable (fun x => μ (y x) + ε) volume u₀ u₁ :=
        (hg_int u₀ u₁ hu₀_IccT ⟨hu₀_pos.le.trans hu₀_lt_u₁.le, hu₁_lt_T.le⟩).add
          intervalIntegrable_const
      have hpt : ∀ x ∈ Icc u₀ u₁, F p (y x) ≤ μ (y x) + ε := by
        intro x hx
        have hdist : dist x u₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
          have : u₁ ≤ u₀ + δ / 2 := min_le_right _ _
          linarith [hx.2]
        have hx_ball := hδ_ball (hI_u₀u₁ hx) hdist
        rw [Real.dist_eq] at hx_ball
        have hle := le_trans (le_abs_self _) hx_ball.le
        linarith [sub_nonpos.mpr hp_le]
      have hint_le : ∫ x in u₀..u₁, F p (y x) ≤ ∫ x in u₀..u₁, (μ (y x) + ε) := by
        refine intervalIntegral.integral_mono_on hu₀_lt_u₁.le hF_int hμ_add_int hpt
      have hint_eval : ∫ x in u₀..u₁, (μ (y x) + ε) =
          (∫ x in u₀..u₁, μ (y x)) + ε * (u₁ - u₀) := by
        rw [intervalIntegral.integral_add
          (hg_int u₀ u₁ hu₀_IccT ⟨hu₀_pos.le.trans hu₀_lt_u₁.le, hu₁_lt_T.le⟩)
          intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      have hadj : (∫ x in s..u₀, μ (y x)) + ∫ x in u₀..u₁, μ (y x) =
          ∫ x in s..u₁, μ (y x) :=
        intervalIntegral.integral_add_adjacent_intervals
          (hg_int s u₀ ⟨hs0.le, hsT⟩ hu₀_IccT)
          (hg_int u₀ u₁ hu₀_IccT ⟨hu₀_pos.le.trans hu₀_lt_u₁.le, hu₁_lt_T.le⟩)
      have hu₁_mem : u₁ ∈ S := by
        refine ⟨⟨hu₀_Icc.1.trans hu₀_lt_u₁.le, hu₁_le_t⟩, ?_⟩
        linarith [hu₀_mem.2]
      exact False.elim ((not_lt_of_ge (le_csSup hS_bdd hu₁_mem)) hu₀_lt_u₁)
    refine le_of_forall_pos_le_add fun ε hε_pos => ?_
    have h1 := hε ε hε_pos
    have h2 : ε * (t - s) ≤ ε * (t - s + 1) := by nlinarith
    -- use δ = ε / (t - s + 1)
    have hδ : 0 < ε / (t - s + 1) := div_pos hε_pos (by linarith)
    have h3 := hε (ε / (t - s + 1)) hδ
    have h4 : ε / (t - s + 1) * (t - s) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨δ, hδ, hδ_ball⟩ :=
    Metric.continuousWithinAt_iff.mp (hy 0 ⟨le_rfl, ht0.le.trans htT.le⟩) (η / 2) (half_pos hη)
  let s : ℝ := min (t / 2) (min (δ / 2) (η / (2 * (a + C + 1))))
  have hs0 : 0 < s := by positivity
  have hst_lt : s < t := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hs_IccT : s ∈ Icc 0 T := ⟨hs0.le, (hst_lt.trans htT).le⟩
  have hdist : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
    exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hy0_diff : y s - y 0 ≤ η / 2 := by
    have := hδ_ball hs_IccT hdist
    rw [Real.dist_eq] at this
    exact le_trans (le_abs_self _) this.le
  have hs_le_eta : a * s + C * s ≤ η / 2 := by
    have hs_ub : s ≤ η / (2 * (a + C + 1)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have h1 : (a + C) * s ≤ (a + C) * (η / (2 * (a + C + 1))) :=
      mul_le_mul_of_nonneg_left hs_ub (by linarith)
    have h2 : (a + C) * (η / (2 * (a + C + 1))) ≤ η / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith
  have hadj : (∫ x in 0..s, μ (y x)) + ∫ x in s..t, μ (y x) = ∫ x in 0..t, μ (y x) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg_int 0 s ⟨le_rfl, ht0.le.trans htT.le⟩ hs_IccT)
      (hg_int s t hs_IccT ⟨ht0.le, htT.le⟩)
  have hlip0 : (∫ x in s..t, μ (y x)) - ∫ x in 0..t, μ (y x) ≤ C * s := by
    have h := hint_lip 0 s ⟨le_rfl, ht0.le.trans htT.le⟩ hs_IccT
    rw [sub_zero, abs_of_pos hs0] at h
    have hneg : -(∫ x in 0..s, μ (y x)) ≤ |∫ x in 0..s, μ (y x)| := neg_le_abs _
    linarith
  have has_nn : 0 ≤ a * s := mul_nonneg ha hs0.le
  have hmul_a : a * (t - s) = a * t - a * s := by ring
  linarith [hst s hs0 hst_lt]
