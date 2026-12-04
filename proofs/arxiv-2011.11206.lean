import OMAStatements.S_arxiv_2011_11206
import Mathlib

namespace OMA.S_arxiv_2011_11206

open Filter Set
open scoped Topology

lemma crit_dilate (f : ℂ × ℂ → ℂ) (p : ℕ × ℕ) (d : ℕ) (hf : Differentiable ℝ f)
    (hscale : ∀ t : ℝ, 0 < t → ∀ z, f (dilate p t z) = t ^ d • f z)
    (s : ℝ) (hs : 0 < s) (z : ℂ × ℂ) (hz : Critical f z) : Critical f (dilate p s z) := by
  let L : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    ContinuousLinearMap.prodMap ((s ^ p.1) • ContinuousLinearMap.id ℝ ℂ)
      ((s ^ p.2) • ContinuousLinearMap.id ℝ ℂ)
  have hL : ∀ w, L w = dilate p s w := fun w => rfl
  have hLs : Function.Surjective L := by
    intro w
    refine ⟨((s ^ p.1)⁻¹ • w.1, (s ^ p.2)⁻¹ • w.2), ?_⟩
    rw [hL]
    simp only [dilate, smul_smul]
    rw [mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_smul, one_smul]
  have h1 : HasFDerivAt (fun w => f (L w)) ((fderiv ℝ f (L z)).comp L) z :=
    (hf (L z)).hasFDerivAt.comp z L.hasFDerivAt
  have hfun : (fun w => f (L w)) = fun w => (s ^ d) • f w := by
    funext w; rw [hL]; exact hscale s hs w
  rw [hfun] at h1
  have h2 : HasFDerivAt (fun w => (s ^ d) • f w) ((s ^ d) • fderiv ℝ f z) z :=
    (hf z).hasFDerivAt.const_smul (s ^ d : ℝ)
  have heq := h1.unique h2
  intro hsurj
  apply hz
  intro w
  obtain ⟨y, hy⟩ := hsurj ((s ^ d) • w)
  obtain ⟨x, rfl⟩ := hLs y
  refine ⟨x, ?_⟩
  have := congrArg (fun T => T x) heq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply] at this
  rw [← hL] at hy
  rw [hy] at this
  exact smul_right_injective ℂ (pow_ne_zero d hs.ne') this.symm

end OMA.S_arxiv_2011_11206

open Filter Set OMA.S_arxiv_2011_11206 in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_11206.main := by
  intro f p d hf hp1 hp2 hscale
  constructor
  · intro hgood q _ _ γ a b _ _ hcrit ha hb
    have claim : ∀ z : ℂ × ℂ, Critical f z → z.1 = 0 ∨ z.2 = 0 := by
      intro z hz
      by_contra hne
      push Not at hne
      have han : AnalyticAt ℝ (fun s : ℝ => dilate p s z) 0 := by
        unfold dilate
        fun_prop
      have h0 : dilate p 0 z = 0 := by
        simp [dilate, zero_pow hp1.ne', zero_pow hp2.ne']
      have hev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), Critical f (dilate p s z) :=
        eventually_nhdsWithin_of_forall fun s hs => crit_dilate f p d hf hscale s hs z hz
      have t1 : Tendsto (fun s : ℝ => (s ^ p.1)⁻¹ • (dilate p s z).1) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 z.1) := by
        refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)
        simp only [dilate, smul_smul]
        rw [inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hs)), one_smul]
      have t2 : Tendsto (fun s : ℝ => (s ^ p.2)⁻¹ • (dilate p s z).2) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 z.2) := by
        refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)
        simp only [dilate, smul_smul]
        rw [inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hs)), one_smul]
      rcases hgood (fun s => dilate p s z) z.1 z.2 han h0 hev t1 t2 with h | h
      · exact hne.1 h
      · exact hne.2 h
    by_contra hab
    push Not at hab
    have e1 := ha.eventually_ne hab.1
    have e2 := hb.eventually_ne hab.2
    obtain ⟨t, ht1, ht2, ht3⟩ := (hcrit.and (e1.and e2)).exists
    rcases claim _ ht1 with h | h
    · apply ht2; rw [h, smul_zero]
    · apply ht3; rw [h, smul_zero]
  · intro h; exact h p hp1 hp2
