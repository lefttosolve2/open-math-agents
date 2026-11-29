import OMAStatements.S_mo_299520
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Proof of mo-299520

We prove the short-time Gronwall-type bound via a continuity bootstrap argument:
on any subinterval `[0, s]` where `p ≤ 2 * M`, the damped integral is bounded by
`2 * M * u` and the iterated term is bounded by `2 * M ^ 2 * s ^ 2`. Taking the
least point `s ∈ [0, t₀]` where `2 * M ≤ p s` yields a contradiction whenever
`4 * C * M * t₀ ^ 2 < 1`, hence `p ≤ 2 * M` on `[0, t₀]` and the desired bound follows.
-/

open MeasureTheory Set Filter Topology
open OMA.S_mo_299520

private lemma continuousOn_dampedIntegral {T κ : ℝ} {p : ℝ → ℝ}
    (hT : 0 ≤ T) (hp : ContinuousOn p (Icc 0 T)) :
    ContinuousOn (dampedIntegral κ p) (Icc 0 T) := by
  have hfg : ContinuousOn (fun v => Real.exp (κ * v) * p v) (Icc 0 T) :=
    ((continuous_const.mul continuous_id).rexp.continuousOn).mul hp
  have hfg_int : IntervalIntegrable (fun v => Real.exp (κ * v) * p v) volume 0 T := by
    rw [← uIcc_of_le hT] at hfg
    exact hfg.intervalIntegrable
  have hprim : ContinuousOn (fun u => ∫ v in 0..u, Real.exp (κ * v) * p v) (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hfg_int left_mem_uIcc
    rwa [uIcc_of_le hT] at h
  have hprod : ContinuousOn
      (fun u => Real.exp (-(κ * u)) * ∫ v in 0..u, Real.exp (κ * v) * p v) (Icc 0 T) :=
    ((continuous_const.mul continuous_id).neg.rexp.continuousOn).mul hprim
  refine hprod.congr fun u _ => ?_
  dsimp only
  unfold dampedIntegral
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  ext v
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma iteratedTerm_le_of_bound {T κ M s : ℝ} {p : ℝ → ℝ}
    (hT : 0 ≤ T) (hκ : 0 < κ) (hp : ContinuousOn p (Icc 0 T))
    (hp0 : ∀ t ∈ Icc 0 T, 0 ≤ p t) (hs : s ∈ Icc 0 T)
    (hbound : ∀ u ∈ Icc 0 s, p u ≤ 2 * M) :
    iteratedTerm κ p s ≤ 2 * M ^ 2 * s ^ 2 := by
  have hd_cont : ContinuousOn (dampedIntegral κ p) (Icc 0 s) :=
    (continuousOn_dampedIntegral hT hp).mono (Icc_subset_Icc_right hs.2)
  have hd_nonneg : ∀ u ∈ Icc 0 s, 0 ≤ dampedIntegral κ p u := by
    intro u hu
    unfold dampedIntegral
    refine intervalIntegral.integral_nonneg hu.1 fun v hv => ?_
    exact mul_nonneg (Real.exp_nonneg _) (hp0 v ⟨hv.1, hv.2.trans (hu.2.trans hs.2)⟩)
  have hd_le : ∀ u ∈ Icc 0 s, dampedIntegral κ p u ≤ 2 * M * u := by
    intro u hu
    have hsub : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc_right (hu.2.trans hs.2)
    have hcont_u : ContinuousOn (fun v => Real.exp (-(κ * (u - v))) * p v) (Icc 0 u) :=
      (((continuous_const.mul (continuous_const.sub continuous_id)).neg.rexp).continuousOn).mul
        (hp.mono hsub)
    have hint_u : IntervalIntegrable (fun v => Real.exp (-(κ * (u - v))) * p v) volume 0 u := by
      rw [← uIcc_of_le hu.1] at hcont_u
      exact hcont_u.intervalIntegrable
    calc dampedIntegral κ p u
        ≤ ∫ _v in (0 : ℝ)..u, 2 * M := by
          refine intervalIntegral.integral_mono_on hu.1 hint_u intervalIntegrable_const ?_
          intro v hv
          have hexp : Real.exp (-(κ * (u - v))) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            nlinarith [hv.2]
          have hpv0 : 0 ≤ p v := hp0 v (hsub hv)
          have hpvM : p v ≤ 2 * M := hbound v ⟨hv.1, hv.2.trans hu.2⟩
          nlinarith
      _ = 2 * M * u := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  have hcont_s : ContinuousOn
      (fun u => Real.exp (-(κ * (s - u))) * p u * dampedIntegral κ p u) (Icc 0 s) :=
    ((((continuous_const.mul (continuous_const.sub continuous_id)).neg.rexp).continuousOn).mul
      (hp.mono (Icc_subset_Icc_right hs.2))).mul hd_cont
  have hint_s : IntervalIntegrable
      (fun u => Real.exp (-(κ * (s - u))) * p u * dampedIntegral κ p u) volume 0 s := by
    rw [← uIcc_of_le hs.1] at hcont_s
    exact hcont_s.intervalIntegrable
  have hint_rhs : IntervalIntegrable (fun u => 4 * M ^ 2 * u) volume 0 s :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 s
  calc iteratedTerm κ p s
      ≤ ∫ u in (0 : ℝ)..s, 4 * M ^ 2 * u := by
        refine intervalIntegral.integral_mono_on hs.1 hint_s hint_rhs ?_
        intro u hu
        have hexp : Real.exp (-(κ * (s - u))) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith [hu.2]
        have hpu0 : 0 ≤ p u := hp0 u ⟨hu.1, hu.2.trans hs.2⟩
        have hpuM : p u ≤ 2 * M := hbound u hu
        have hdu0 : 0 ≤ dampedIntegral κ p u := hd_nonneg u hu
        have hduM : dampedIntegral κ p u ≤ 2 * M * u := hd_le u hu
        have h1 : Real.exp (-(κ * (s - u))) * p u ≤ 2 * M := by nlinarith
        have h2 : 0 ≤ Real.exp (-(κ * (s - u))) * p u := mul_nonneg (Real.exp_nonneg _) hpu0
        nlinarith
    _ = 2 * M ^ 2 * s ^ 2 := by
        have hderiv : ∀ u ∈ uIcc 0 s,
            HasDerivAt (fun x => 2 * M ^ 2 * (x * x)) (4 * M ^ 2 * u) u := by
          intro u _
          have h := (HasDerivAt.mul (hasDerivAt_id u) (hasDerivAt_id u)).const_mul (2 * M ^ 2)
          simp only [id_eq] at h
          rw [show 2 * M ^ 2 * (1 * u + u * 1) = 4 * M ^ 2 * u by ring] at h
          exact h
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rhs]
        ring

theorem OMA.solution : type_of% @OMA.S_mo_299520.main := by
  intro T C κ p a hT hC hκ hp ha hp0 ha0 hineq M hM haM t₀ ht₀ hsmall
  have hboot : ∀ u ∈ Icc 0 t₀, p u ≤ 2 * M := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := Icc 0 t₀ ∩ p ⁻¹' Ici (2 * M)
    have hS_ne : S.Nonempty := by
      rcases hnot with ⟨u, hu, hpu⟩
      exact ⟨u, hu, le_of_lt hpu⟩
    have hS_closed : IsClosed S :=
      (hp.mono (Icc_subset_Icc_right ht₀.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_compact : IsCompact S :=
      IsCompact.of_isClosed_subset isCompact_Icc hS_closed inter_subset_left
    rcases hS_compact.exists_isLeast hS_ne with ⟨s, ⟨hs_Icc, hs_ge⟩, hs_least⟩
    change 2 * M ≤ p s at hs_ge
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le hs_Icc.1 with h0 | hpos
      · exfalso
        have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
        have hp_zero : p 0 ≤ a 0 + C * iteratedTerm κ p 0 := hineq 0 h0_mem
        have hiter0 : iteratedTerm κ p 0 = 0 := intervalIntegral.integral_same
        have ha0M : a 0 ≤ M := haM 0 h0_mem
        rw [hiter0] at hp_zero
        rw [← h0] at hs_ge
        linarith
      · exact hpos
    have hlt_s : ∀ u ∈ Ico 0 s, p u ≤ 2 * M := by
      intro u hu
      by_contra hgt
      push Not at hgt
      have huS : u ∈ S := ⟨⟨hu.1, hu.2.le.trans hs_Icc.2⟩, le_of_lt hgt⟩
      exact not_le_of_gt hu.2 (hs_least huS)
    have hps_le : p s ≤ 2 * M := by
      have hsub : Ico 0 s ⊆ Icc 0 T := fun u hu => ⟨hu.1, hu.2.le.trans (hs_Icc.2.trans ht₀.2)⟩
      have htend : Tendsto p (𝓝[<] s) (𝓝 (p s)) := by
        have h1 : Tendsto p (𝓝[Icc 0 T] s) (𝓝 (p s)) :=
          hp s ⟨hs_Icc.1, hs_Icc.2.trans ht₀.2⟩
        have h2 : 𝓝[<] s ≤ 𝓝[Icc 0 T] s :=
          nhdsWithin_le_iff.mpr (mem_of_superset (Ico_mem_nhdsLT hs_pos) hsub)
        exact h1.mono_left h2
      have hev : ∀ᶠ u in 𝓝[<] s, p u ≤ 2 * M :=
        mem_of_superset (Ico_mem_nhdsLT hs_pos) hlt_s
      exact le_of_tendsto htend hev
    have hbound_s : ∀ u ∈ Icc 0 s, p u ≤ 2 * M := by
      intro u hu
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · exact hps_le
      · exact hlt_s u ⟨hu.1, hlt⟩
    have hs_T : s ∈ Icc 0 T := ⟨hs_Icc.1, hs_Icc.2.trans ht₀.2⟩
    have hiter_s : iteratedTerm κ p s ≤ 2 * M ^ 2 * s ^ 2 :=
      iteratedTerm_le_of_bound hT hκ hp hp0 hs_T hbound_s
    have hsq : s ^ 2 ≤ t₀ ^ 2 := by nlinarith [hs_Icc.1, hs_Icc.2]
    have hps_ineq : p s ≤ a s + C * iteratedTerm κ p s := hineq s hs_T
    have has_le : a s ≤ M := haM s hs_T
    have h1 : C * iteratedTerm κ p s ≤ C * (2 * M ^ 2 * s ^ 2) :=
      mul_le_mul_of_nonneg_left hiter_s hC.le
    have h2 : C * (2 * M ^ 2 * s ^ 2) ≤ C * (2 * M ^ 2 * t₀ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) hC.le
    have h3 : C * (2 * M ^ 2 * t₀ ^ 2) < (1 / 2) * M := by
      nlinarith [hM, hsmall]
    linarith
  have hiter_t₀ : iteratedTerm κ p t₀ ≤ 2 * M ^ 2 * t₀ ^ 2 :=
    iteratedTerm_le_of_bound hT hκ hp hp0 ht₀ hboot
  have hpt₀ : p t₀ ≤ a t₀ + C * iteratedTerm κ p t₀ := hineq t₀ ht₀
  have h1 : C * iteratedTerm κ p t₀ ≤ C * (2 * M ^ 2 * t₀ ^ 2) :=
    mul_le_mul_of_nonneg_left hiter_t₀ hC.le
  have h2 : 0 ≤ C * M ^ 2 * t₀ ^ 2 := by positivity
  linarith
