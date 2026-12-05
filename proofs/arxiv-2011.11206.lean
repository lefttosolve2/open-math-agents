import OMAStatements.S_arxiv_2011_11206

open Filter Set
open scoped Topology

namespace OMA.Aux
open OMA.S_arxiv_2011_11206

lemma crit_dilate (f : ℂ × ℂ → ℂ) (p : ℕ × ℕ) (d : ℕ) (hf : Differentiable ℝ f)
    (hrad : ∀ t : ℝ, 0 < t → ∀ z, f (dilate p t z) = t ^ d • f z)
    (t : ℝ) (ht : 0 < t) (z : ℂ × ℂ) (hz : Critical f z) : Critical f (dilate p t z) := by
  intro hs
  apply hz
  let L : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    ((t ^ p.1) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod ((t ^ p.2) • ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hL : ∀ w, L w = dilate p t w := by
    intro w; simp [L, dilate]
  have h1 : HasFDerivAt (f ∘ L) ((fderiv ℝ f (dilate p t z)).comp L) z := by
    have := (hf (L z)).hasFDerivAt.comp z L.hasFDerivAt
    rwa [hL] at this
  have h2 : HasFDerivAt (f ∘ L) ((t ^ d) • fderiv ℝ f z) z := by
    have : f ∘ L = fun w => t ^ d • f w := by
      funext w; simp [hL, hrad t ht]
    rw [this]
    exact (hf z).hasFDerivAt.const_smul (t ^ d)
  have heq := h1.unique h2
  intro w
  obtain ⟨v, hv⟩ := hs ((t ^ d) • w)
  refine ⟨((t ^ p.1)⁻¹ • v.1, (t ^ p.2)⁻¹ • v.2), ?_⟩
  have hLv : L ((t ^ p.1)⁻¹ • v.1, (t ^ p.2)⁻¹ • v.2) = v := by
    rw [hL]; simp [dilate, ht.ne']
  have htd : (t ^ d) ≠ 0 := pow_ne_zero _ ht.ne'
  have := DFunLike.congr_fun heq ((t ^ p.1)⁻¹ • v.1, (t ^ p.2)⁻¹ • v.2)
  rw [ContinuousLinearMap.comp_apply, hLv, hv] at this
  change t ^ d • w = t ^ d • fderiv ℝ f z ((t ^ p.1)⁻¹ • v.1, (t ^ p.2)⁻¹ • v.2) at this
  exact (smul_right_injective ℂ htd this).symm

end OMA.Aux

open OMA.S_arxiv_2011_11206 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_11206.main := by
  intro f p d hf hp1 hp2 hrad
  constructor
  · intro hP q hq1 hq2 γ a b hγ h0 hcrit ha hb
    by_contra hab
    push Not at hab
    have ha' := ha.eventually_ne hab.1
    have hb' := hb.eventually_ne hab.2
    obtain ⟨t, ht, hc, h1, h2⟩ :=
      (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioi (0:ℝ)) (hcrit.and (ha'.and hb'))).exists
    have hu : (γ t).1 ≠ 0 := by
      intro h; apply h1; simp [h]
    have hv : (γ t).2 ≠ 0 := by
      intro h; apply h2; simp [h]
    have key := hP (fun s => dilate p s (γ t)) (γ t).1 (γ t).2 ?_ ?_ ?_ ?_ ?_
    · rcases key with h | h
      · exact hu h
      · exact hv h
    · show AnalyticAt ℝ (fun s : ℝ => ((s ^ p.1) • (γ t).1, (s ^ p.2) • (γ t).2)) 0
      exact ((analyticAt_id.pow p.1).smul analyticAt_const).prod
        ((analyticAt_id.pow p.2).smul analyticAt_const)
    · simp [dilate, hp1.ne', hp2.ne']
    · exact eventually_nhdsWithin_of_forall fun s hs =>
        OMA.Aux.crit_dilate f p d hf hrad s hs _ hc
    · refine (tendsto_const_nhds (x := (γ t).1)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (inv_smul_smul₀ (pow_ne_zero _ (ne_of_gt hs)) _).symm
    · refine (tendsto_const_nhds (x := (γ t).2)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (inv_smul_smul₀ (pow_ne_zero _ (ne_of_gt hs)) _).symm
  · intro h
    exact h p hp1 hp2
