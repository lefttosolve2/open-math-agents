import OMAStatements.S_arxiv_2011_11206
import Mathlib

namespace OMA.S_arxiv_2011_11206

open Filter Set
open scoped Topology

/-- The critical set is invariant under the positive weighted dilation. -/
lemma critical_dilate (f : ℂ × ℂ → ℂ) (p : ℕ × ℕ) (d : ℕ) (hf : Differentiable ℝ f)
    (hs : ∀ t : ℝ, 0 < t → ∀ z, f (dilate p t z) = t ^ d • f z)
    (t : ℝ) (ht : 0 < t) (z : ℂ × ℂ) (hz : Critical f z) : Critical f (dilate p t z) := by
  intro hsurj
  apply hz
  obtain ⟨D, hDapp⟩ : ∃ D : ℂ × ℂ →L[ℝ] ℂ × ℂ, ∀ w, D w = dilate p t w :=
    ⟨((t ^ p.1) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      ((t ^ p.2) • ContinuousLinearMap.snd ℝ ℂ ℂ), fun w => rfl⟩
  have h1 : HasFDerivAt (fun w => f (D w)) ((fderiv ℝ f (D z)).comp D) z :=
    ((hf (D z)).hasFDerivAt).comp z D.hasFDerivAt
  have h2 : HasFDerivAt (fun w => f (D w)) ((t ^ d) • fderiv ℝ f z) z := by
    have hfun : (fun w => f (D w)) = (t ^ d) • f := by
      funext w
      rw [hDapp, hs t ht]
      rfl
    rw [hfun]
    exact (hf z).hasFDerivAt.const_smul (t ^ d)
  have h3 := h1.unique h2
  intro y
  obtain ⟨w, hw⟩ := hsurj y
  have hp1 : (t ^ p.1) ≠ 0 := (pow_pos ht _).ne'
  have hp2 : (t ^ p.2) ≠ 0 := (pow_pos ht _).ne'
  have hDu : D ((t ^ p.1)⁻¹ • w.1, (t ^ p.2)⁻¹ • w.2) = w := by
    rw [hDapp]
    exact Prod.ext (smul_inv_smul₀ hp1 w.1) (smul_inv_smul₀ hp2 w.2)
  refine ⟨(t ^ d) • ((t ^ p.1)⁻¹ • w.1, (t ^ p.2)⁻¹ • w.2), ?_⟩
  have h4 := congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ => L ((t ^ p.1)⁻¹ • w.1, (t ^ p.2)⁻¹ • w.2)) h3
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply] at h4
  rw [map_smul, ← h4, hDu, hDapp]
  exact hw

/-- A limit of a function which is frequently zero is zero. -/
lemma limit_zero_of_frequently (g : ℝ → ℂ) (c : ℂ)
    (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 c))
    (hfr : ∃ᶠ t in 𝓝[>] (0 : ℝ), g t = 0) : c = 0 := by
  by_contra hne
  have hev := hg.eventually_ne hne
  obtain ⟨t, h1, h2⟩ := (hfr.and_eventually hev).exists
  exact h2 h1

end OMA.S_arxiv_2011_11206

open OMA.S_arxiv_2011_11206 Filter Set Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_11206.main := by
  intro f p d hf hp1 hp2 hs
  constructor
  · intro hG q _ _
    have hcrit : ∀ z : ℂ × ℂ, Critical f z → z.1 = 0 ∨ z.2 = 0 := by
      intro z hz
      refine hG (fun t : ℝ => dilate p t z) z.1 z.2 ?_ ?_ ?_ ?_ ?_
      · have h1 : AnalyticAt ℝ (fun t : ℝ => t ^ p.1 • z.1) 0 :=
          (analyticAt_id.pow p.1).smul analyticAt_const
        have h2 : AnalyticAt ℝ (fun t : ℝ => t ^ p.2 • z.2) 0 :=
          (analyticAt_id.pow p.2).smul analyticAt_const
        exact h1.prod h2
      · show ((0 : ℝ) ^ p.1 • z.1, (0 : ℝ) ^ p.2 • z.2) = 0
        rw [zero_pow hp1.ne', zero_pow hp2.ne', zero_smul, zero_smul]
        rfl
      · refine eventually_nhdsWithin_of_forall fun t ht => ?_
        exact critical_dilate f p d hf hs t ht z hz
      · refine tendsto_const_nhds.congr' ?_
        refine eventually_nhdsWithin_of_forall fun t ht => ?_
        have hne : (t ^ p.1) ≠ 0 := (pow_pos ht _).ne'
        exact (inv_smul_smul₀ hne z.1).symm
      · refine tendsto_const_nhds.congr' ?_
        refine eventually_nhdsWithin_of_forall fun t ht => ?_
        have hne : (t ^ p.2) ≠ 0 := (pow_pos ht _).ne'
        exact (inv_smul_smul₀ hne z.2).symm
    intro γ a b _ _ hc ha hb
    have hfreq : ∃ᶠ t in 𝓝[>] (0 : ℝ), (γ t).1 = 0 ∨ (γ t).2 = 0 :=
      (hc.mono fun t ht => hcrit _ ht).frequently
    rcases frequently_or_distrib.mp hfreq with h | h
    · left
      refine limit_zero_of_frequently _ a ha (h.mono fun t ht => ?_)
      rw [ht, smul_zero]
    · right
      refine limit_zero_of_frequently _ b hb (h.mono fun t ht => ?_)
      rw [ht, smul_zero]
  · intro h
    exact h p hp1 hp2
