import OMAStatements.S_mo_477605
import Mathlib

-- Problem: mo-477605
-- Upstream: https://mathoverflow.net/questions/477605
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
namespace OMA.Aux477605
open Filter Topology OMA.S_mo_477605

lemma peak_pos (k p u : ℝ) (hu : 0 < u) :
    peak k p u = Real.exp (-k * |Real.log u| ^ p - Real.log u) := if_pos hu

lemma peak_exp (k p t : ℝ) :
    peak k p (Real.exp t) = Real.exp (-k * |t| ^ p - t) := by
  rw [peak_pos _ _ _ (Real.exp_pos t), Real.log_exp]

lemma not_diff_abs_rpow (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ DifferentiableAt ℝ (fun t : ℝ => |t| ^ p) 0 := by
  intro hd
  have h1 := hd.hasDerivAt.tendsto_slope_zero_right
  have h2 : Tendsto (fun t : ℝ => t ^ (p - 1)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith)
  refine not_tendsto_nhds_of_tendsto_atTop (h2.congr' ?_) _ h1
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Set.mem_Ioi] at ht
  simp only [zero_add, abs_zero, Real.zero_rpow hp0.ne', sub_zero, smul_eq_mul,
    abs_of_pos ht]
  rw [Real.rpow_sub_one ht.ne']
  field_simp

end OMA.Aux477605

open OMA.Aux477605 in
open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_477605.main := by
  intro k hk
  have hev : ∀ p : ℝ, OMA.S_mo_477605.peak k p =ᶠ[𝓝 1]
      fun u => Real.exp (-k * |Real.log u| ^ p - Real.log u) := by
    intro p
    filter_upwards [lt_mem_nhds one_pos] with u hu
    exact peak_pos _ _ _ hu
  -- smooth branches for p = 1
  have hg : ∀ c : ℝ, HasDerivAt (fun u => Real.exp (c * Real.log u - Real.log u)) (c - 1) 1 := by
    intro c
    have hl := Real.hasDerivAt_log (one_ne_zero (α := ℝ))
    have := (((hl.const_mul c).sub hl).exp)
    exact this.congr_deriv (by simp)
  have hlo : ∀ u : ℝ, 0 < u → u ≤ 1 →
      OMA.S_mo_477605.peak k 1 u = Real.exp (k * Real.log u - Real.log u) := by
    intro u hu hu1
    rw [peak_pos _ _ _ hu, Real.rpow_one, abs_of_nonpos (Real.log_nonpos hu.le hu1)]
    ring_nf
  have hhi : ∀ u : ℝ, 1 ≤ u →
      OMA.S_mo_477605.peak k 1 u = Real.exp ((-k) * Real.log u - Real.log u) := by
    intro u hu1
    rw [peak_pos _ _ _ (by linarith), Real.rpow_one, abs_of_nonneg (Real.log_nonneg hu1)]
  have hL : HasDerivWithinAt (OMA.S_mo_477605.peak k 1) (k - 1) (Set.Iic 1) 1 := by
    refine (hg k).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hlo 1 one_pos le_rfl)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds one_pos)] with u h1 h0
    exact hlo u h0 h1
  have hR : HasDerivWithinAt (OMA.S_mo_477605.peak k 1) (-k - 1) (Set.Ici 1) 1 := by
    refine (hg (-k)).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hhi 1 le_rfl)
    filter_upwards [self_mem_nhdsWithin] with u h1
    exact hhi u h1
  refine ⟨?_, ⟨hL, hR, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro p hp
    refine HasDerivAt.congr_of_eventuallyEq ?_ (hev p)
    have hl := Real.hasDerivAt_log (one_ne_zero (α := ℝ))
    have ha := (hasDerivAt_abs_rpow (Real.log 1) hp).comp 1 hl
    have := (((ha.const_mul (-k)).sub hl).exp)
    exact this.congr_deriv (by simp [Real.zero_rpow (by linarith : p ≠ 0)])
  · intro hd
    have e1 := hL.derivWithin (uniqueDiffWithinAt_Iic 1)
    have e2 := hR.derivWithin (uniqueDiffWithinAt_Ici 1)
    rw [hd.derivWithin (uniqueDiffWithinAt_Iic 1)] at e1
    rw [hd.derivWithin (uniqueDiffWithinAt_Ici 1)] at e2
    linarith
  · have hφ : HasDerivAt (fun h : ℝ => Real.exp ((-k) * Real.log (1 + h) - Real.log (1 + h))
        - Real.exp (k * Real.log (1 - h) - Real.log (1 - h))) (-2) 0 := by
      have a := (hg (-k)).comp_of_eq (x := (0:ℝ)) ((hasDerivAt_id (0:ℝ)).const_add 1) (by simp)
      have b := (hg k).comp_of_eq (x := (0:ℝ)) ((hasDerivAt_id (0:ℝ)).const_sub 1) (by simp)
      have := a.sub b
      exact this.congr_deriv (by ring)
    have ht := (hφ.tendsto_slope_zero_right).const_mul (1/2 : ℝ)
    have hv : (1/2 : ℝ) * (-2) = -1 := by norm_num
    rw [hv] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds one_pos)] with h h0 h1
    simp only [Set.mem_Ioi] at h0
    simp only [zero_add, sub_zero, add_zero, Real.log_one, mul_zero, sub_self, smul_eq_mul]
    rw [hhi (1 + h) (by linarith), hlo (1 - h) (by linarith) (by linarith)]
    field_simp
  · intro p hp0 hp1 hd
    apply not_diff_abs_rpow p hp0 hp1
    have hd2 : DifferentiableAt ℝ (fun t : ℝ =>
        -Real.log (Real.exp t * OMA.S_mo_477605.peak k p (Real.exp t)) / k) 0 := by
      have he : DifferentiableAt ℝ Real.exp 0 := Real.differentiableAt_exp
      have hf : DifferentiableAt ℝ (fun t => OMA.S_mo_477605.peak k p (Real.exp t)) 0 := by
        have hd' : DifferentiableAt ℝ (OMA.S_mo_477605.peak k p) (Real.exp 0) := by simpa using hd
        exact hd'.comp 0 he
      refine (((he.mul hf).log ?_).neg).div_const k
      simp [peak_exp]
    convert hd2 using 1
    ext t
    rw [peak_exp, ← Real.exp_add, Real.log_exp]
    field_simp
    ring
  · intro u hu hu1
    rw [hlo u hu hu1, Real.rpow_def_of_pos hu]
    ring_nf
  · intro p m u hp hu hu1 hm
    have hlog : Real.log u < 0 := Real.log_neg hu hu1
    set L := -Real.log u with hLdef
    have hL0 : 0 < L := by linarith
    rw [peak_pos _ _ _ hu, Real.rpow_def_of_pos hu, Real.exp_le_exp,
      abs_of_neg hlog, ← hLdef]
    have hpow : L ^ p = L ^ (p - 1) * L := by
      rw [Real.rpow_sub_one hL0.ne']; field_simp
    rw [hpow]
    have : (m + 1) * L ≤ k * L ^ (p - 1) * L := mul_le_mul_of_nonneg_right hm hL0.le
    nlinarith
