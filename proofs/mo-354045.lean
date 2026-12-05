import OMAStatements.S_mo_354045
import Mathlib

open scoped ContDiff Topology
open Set Filter OMA.S_mo_354045

private noncomputable def cutoff : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def mult (t x : ℝ) : ℝ :=
  expNegInvGlue (x - t) * cutoff x

private theorem smooth_mult (t : ℝ) : ContDiff ℝ ∞ (mult t) :=
  (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul cutoff.contDiff

private theorem continuous_deriv_mult (j : ℕ) :
    Continuous (fun p : ℝ × ℝ => iteratedDeriv j (mult p.1) p.2) := by
  have he (p : ℝ × ℝ) :
      iteratedDeriv j (mult p.1) p.2 =
        ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * iteratedDeriv i expNegInvGlue (p.2 - p.1) *
            iteratedDeriv (j - i) (cutoff : ℝ → ℝ) p.2 := by
    unfold mult
    have hs : ContDiffAt ℝ j (fun x : ℝ => expNegInvGlue (x - p.1)) p.2 :=
      (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    rw [iteratedDeriv_fun_mul hs cutoff.contDiff.contDiffAt]
    simp only [iteratedDeriv_comp_sub_const]
  simp_rw [he]
  apply continuous_finsetSum
  intro i _
  have h₁ : Continuous (iteratedDeriv i expNegInvGlue) :=
    ContDiff.continuous_iteratedDeriv i expNegInvGlue.contDiff (WithTop.coe_le_coe.mpr (show (i : ℕ∞) ≤ ⊤ from le_top))
  have h₂ : Continuous (iteratedDeriv (j - i) (cutoff : ℝ → ℝ)) :=
    (ContDiff.continuous_iteratedDeriv (j - i)
      (cutoff.contDiff : ContDiff ℝ ∞ (cutoff : ℝ → ℝ)) (WithTop.coe_le_coe.mpr (show ((j - i : ℕ) : ℕ∞) ≤ ⊤ from le_top)))
  exact (continuous_const.mul (h₁.comp (continuous_snd.sub continuous_fst))).mul
    (h₂.comp continuous_snd)

private theorem approx_derivs (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ j ≤ p, ∀ x ∈ Icc (-2 : ℝ) 2,
      |iteratedDeriv j (mult t) x - iteratedDeriv j (mult 0) x| < ε := by
  have h (j : ℕ) : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ Icc (-2 : ℝ) 2,
      |iteratedDeriv j (mult t) x - iteratedDeriv j (mult 0) x| < ε := by
    have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
      (hcomp.uniformContinuousOn_of_continuous (continuous_deriv_mult j).continuousOn) ε hε
    have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) (min 1 δ) :=
      Ioo_mem_nhdsGT (lt_min zero_lt_one hδ)
    filter_upwards [hnear] with t ht x hx
    have ht₁ : t < 1 := ht.2.trans_le (min_le_left _ _)
    have htδ : t < δ := ht.2.trans_le (min_le_right _ _)
    have htx : (t, x) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2 := ⟨⟨ht.1.le, ht₁.le⟩, hx⟩
    have h0x : ((0 : ℝ), x) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2 := ⟨by norm_num, hx⟩
    have hd : dist (t, x) (0, x) < δ := by
      simpa [Prod.dist_eq, Real.dist_eq, abs_of_pos ht.1, hδ] using htδ
    simpa [Real.dist_eq] using hu (t, x) htx (0, x) h0x hd
  have hh := (eventually_all_finset (Finset.range (p + 1))).2 (fun j _ => h j)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, hh⟩ := (ht.and hh).exists
  exact ⟨t, ht.1, ht.2, fun j hj => hh j (Finset.mem_range.mpr (by omega))⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354045.main) := by
  intro h
  obtain ⟨p, ε, hε, hp⟩ := h (mult 0) (smooth_mult 0)
  obtain ⟨t, ht, ht₁, hclose⟩ := approx_derivs p hε
  have hout : EqOn (mult t) (mult 0) (Icc (-2 : ℝ) 2)ᶜ := by
    intro x hx
    have hz : cutoff x = 0 := cutoff.zero_of_le_dist (by
      change (2 : ℝ) ≤ dist x 0
      rw [Real.dist_eq, sub_zero, le_abs]
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
      rcases hx with hx | hx
      · exact Or.inr (by linarith)
      · exact Or.inl hx.le)
    simp [mult, hz]
  have hsub : sectionKernel (mult 0) ⊆ sectionKernel (mult t) := by
    intro u hu
    refine ⟨hu.1, fun x => ?_⟩
    rcases mul_eq_zero.mp (hu.2 x) with hz | hz
    · simp only [mult, sub_zero, mul_eq_zero, expNegInvGlue.zero_iff_nonpos] at hz
      rcases hz with hx | hx
      · simp [mult, expNegInvGlue.zero_of_nonpos (by linarith : x - t ≤ 0)]
      · simp [mult, hx]
    · simp [hz]
  have hke := hp (mult t) (smooth_mult t) hout hclose hsub
  let u (x : ℝ) := expNegInvGlue x * expNegInvGlue (t - x)
  have hu : u ∈ sectionKernel (mult t) := by
    refine ⟨expNegInvGlue.contDiff.mul
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)), fun x => ?_⟩
    rcases le_total x t with hx | hx
    · simp [mult, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx)]
    · simp [u, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx)]
  rw [← hke] at hu
  have hcut : cutoff (t / 2) = 1 := cutoff.one_of_mem_closedBall (by
    change dist (t / 2) 0 ≤ 1
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith)
  have hpos : 0 < mult 0 (t / 2) * u (t / 2) := by
    simp only [mult, sub_zero, hcut, mul_one, u]
    exact mul_pos (expNegInvGlue.pos_of_pos (by positivity))
      (mul_pos (expNegInvGlue.pos_of_pos (by positivity))
        (expNegInvGlue.pos_of_pos (by linarith)))
  exact hpos.ne' (hu.2 (t / 2))
