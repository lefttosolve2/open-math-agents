import OMAStatements.S_arxiv_2011_11206
import Mathlib

namespace OMA.X_arxiv_2011_11206
open OMA.S_arxiv_2011_11206 Filter Set
open scoped Topology

noncomputable def Dl (p : ℕ × ℕ) (s : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  ContinuousLinearMap.prodMap ((s ^ p.1) • ContinuousLinearMap.id ℝ ℂ)
    ((s ^ p.2) • ContinuousLinearMap.id ℝ ℂ)

theorem Dl_apply (p : ℕ × ℕ) (s : ℝ) (z : ℂ × ℂ) : Dl p s z = dilate p s z := rfl

theorem Dl_surj (p : ℕ × ℕ) (s : ℝ) (hs : 0 < s) : Function.Surjective (Dl p s) := by
  intro w
  refine ⟨((s ^ p.1)⁻¹ • w.1, (s ^ p.2)⁻¹ • w.2), ?_⟩
  have h1 : s ^ p.1 ≠ 0 := pow_ne_zero _ hs.ne'
  have h2 : s ^ p.2 ≠ 0 := pow_ne_zero _ hs.ne'
  rw [Dl_apply]
  simp only [dilate, smul_smul, mul_inv_cancel₀ h1, mul_inv_cancel₀ h2, one_smul]

theorem crit_dilate (f : ℂ × ℂ → ℂ) (p : ℕ × ℕ) (d : ℕ) (hf : Differentiable ℝ f)
    (hhom : ∀ t : ℝ, 0 < t → ∀ z, f (dilate p t z) = t ^ d • f z)
    (c : ℂ × ℂ) (hc : Critical f c) (s : ℝ) (hs : 0 < s) : Critical f (dilate p s c) := by
  intro hsurj
  apply hc
  have hfun : f ∘ (Dl p s) = fun z => s ^ d • f z := by
    funext z; simp [Dl_apply, hhom s hs]
  have hd1 : fderiv ℝ (f ∘ (Dl p s)) c = (fderiv ℝ f (Dl p s c)).comp (Dl p s) := by
    rw [fderiv_comp c (hf _) (Dl p s).differentiableAt, ContinuousLinearMap.fderiv]
  have hd2 : fderiv ℝ (fun z => s ^ d • f z) c = s ^ d • fderiv ℝ f c :=
    ((hf c).hasFDerivAt.const_smul (s ^ d)).fderiv
  rw [hfun, hd2] at hd1
  have hsd : s ^ d ≠ 0 := pow_ne_zero _ hs.ne'
  intro y
  rw [← Dl_apply] at hsurj
  obtain ⟨u, hu⟩ := (hsurj.comp (Dl_surj p s hs)) (s ^ d • y)
  refine ⟨u, ?_⟩
  have := congrArg (fun L : (ℂ × ℂ) →L[ℝ] ℂ => L u) hd1
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply] at this
  have hu' : (fderiv ℝ f (Dl p s c)) (Dl p s u) = s ^ d • y := hu
  rw [hu'] at this
  exact smul_right_injective ℂ hsd this

theorem good_imp (f : ℂ × ℂ → ℂ) (p : ℕ × ℕ) (d : ℕ) (hf : Differentiable ℝ f)
    (hp1 : 0 < p.1) (hp2 : 0 < p.2)
    (hhom : ∀ t : ℝ, 0 < t → ∀ z, f (dilate p t z) = t ^ d • f z)
    (hg : GoodWeight f p) (c : ℂ × ℂ) (hc : Critical f c) : c.1 = 0 ∨ c.2 = 0 := by
  have han : AnalyticAt ℝ (fun t : ℝ => dilate p t c) 0 := by
    simp only [dilate]
    exact ((analyticAt_id.pow p.1).smul analyticAt_const).prod
      ((analyticAt_id.pow p.2).smul analyticAt_const)
  apply hg (fun t => dilate p t c) c.1 c.2 han
  · simp [dilate, zero_pow hp1.ne', zero_pow hp2.ne']
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact crit_dilate f p d hf hhom c hc t ht
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [dilate, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), one_smul]
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [dilate, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), one_smul]

theorem good_of (f : ℂ × ℂ → ℂ) (h : ∀ c, Critical f c → c.1 = 0 ∨ c.2 = 0) (q : ℕ × ℕ) :
    GoodWeight f q := by
  intro γ a b _ _ hcrit ha hb
  by_contra hab
  rw [not_or] at hab
  have e1 := ha.eventually_ne hab.1
  have e2 := hb.eventually_ne hab.2
  obtain ⟨t, h1, h2, h3⟩ := (hcrit.and (e1.and e2)).exists
  rcases h (γ t) h1 with h4 | h4
  · apply h2; rw [h4, smul_zero]
  · apply h3; rw [h4, smul_zero]

end OMA.X_arxiv_2011_11206

open OMA.X_arxiv_2011_11206 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_11206.main := by
  intro f p d hf hp1 hp2 hhom
  constructor
  · intro hg q _ _
    exact good_of f (good_imp f p d hf hp1 hp2 hhom hg) q
  · intro h
    exact h p hp1 hp2
