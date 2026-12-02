import OMAStatements.S_mo_137141
import Mathlib

-- The y-derivative of the sheared function is ∂_y f at (x, y + x), so x ↦ D x + x is another
-- centering germ for f. Since ∂_y(∂_y f)(0) ≠ 0, strict differentiability of ∂_y f at 0 forces
-- B x = D x + x near 0. Then x ↦ f (x, B x) and x ↦ shear f (x, D x) agree near 0, and so do
-- all their Taylor coefficients at 0.

namespace OMA.Proof_mo_137141

open Filter OMA.S_mo_137141
open scoped Topology

theorem main_proof : ∀ (f : Plane → ℂ) (hf : AnalyticOnNhd ℂ f Set.univ)
    (h0 : f 0 = 0) (hx : dx f 0 = 0) (hy : dy f 0 = 0)
    (hxx : dx (dx f) 0 = 0) (hxy : dx (dy f) 0 = 0) (hyy : dy (dy f) 0 ≠ 0)
    (B D : ℂ → ℂ) (hB : Centers f B) (hD : Centers (shear f) D)
    (k : ℕ) (hlower : ∀ j < k, coeff j f B = 0),
    coeff k f B = coeff k (shear f) D := by
  intro f hf h0 hx hy hxx hxy hyy B D hB hD k hlower
  have hfC : ContDiff ℂ 2 f := hf.contDiff
  have hgC : ContDiff ℂ 1 (dy f) :=
    (hfC.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hshear : ∀ p : Plane, dy (shear f) p = dy f (p.1, p.2 + p.1) := by
    intro p
    let A : Plane →L[ℂ] Plane := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
      (ContinuousLinearMap.snd ℂ ℂ ℂ + ContinuousLinearMap.fst ℂ ℂ ℂ)
    have hA : shear f = f ∘ A := rfl
    have hd : HasFDerivAt (shear f) ((fderiv ℂ f (A p)).comp A) p := by
      rw [hA]
      exact ((hfC.differentiable (by norm_num)) (A p)).hasFDerivAt.comp p A.hasFDerivAt
    simp only [dy]
    rw [hd.fderiv]
    simp [A]
  set c : ℂ := dy (dy f) 0 with hc
  have hstrict : HasStrictFDerivAt (dy f) (fderiv ℂ (dy f) 0) 0 :=
    hgC.hasStrictFDerivAt (by norm_num)
  have hBt : Tendsto B (𝓝 0) (𝓝 0) := by
    have := hB.1.continuousAt
    rwa [ContinuousAt, hB.2.1] at this
  have hDt : Tendsto (fun x => D x + x) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto D (𝓝 0) (𝓝 0) := by
      have := hD.1.continuousAt
      rwa [ContinuousAt, hD.2.1] at this
    simpa using h1.add (tendsto_id (x := 𝓝 (0 : ℂ)))
  have hT : Tendsto (fun x : ℂ => (((x, B x) : Plane), ((x, D x + x) : Plane))) (𝓝 0)
      (𝓝 ((0 : Plane), (0 : Plane))) := by
    have h1 : Tendsto (fun x : ℂ => ((x, B x) : Plane)) (𝓝 0) (𝓝 (0 : Plane)) := by
      rw [show (0 : Plane) = ((0 : ℂ), (0 : ℂ)) from rfl]
      exact tendsto_id.prodMk_nhds hBt
    have h2 : Tendsto (fun x : ℂ => ((x, D x + x) : Plane)) (𝓝 0) (𝓝 (0 : Plane)) := by
      rw [show (0 : Plane) = ((0 : ℂ), (0 : ℂ)) from rfl]
      exact tendsto_id.prodMk_nhds hDt
    exact h1.prodMk_nhds h2
  have hlo := hstrict.isLittleO.comp_tendsto hT
  have hcpos : 0 < ‖c‖ / 2 := by have := norm_pos_iff.mpr hyy; positivity
  have hev := hlo.def hcpos
  have hEq : ∀ᶠ x in 𝓝 (0 : ℂ), B x = D x + x := by
    filter_upwards [hev, hB.2.2, hD.2.2] with x h1 h2 h3
    rw [hshear] at h3
    simp only [Function.comp] at h1 h3
    rw [h2, h3] at h1
    have hd : ((x, B x) : Plane) - (x, D x + x) = (B x - (D x + x)) • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    have hL : fderiv ℂ (dy f) 0 ((0 : ℂ), (1 : ℂ)) = c := rfl
    rw [hd, map_smul, hL, sub_self, zero_sub, norm_neg, norm_smul, norm_smul] at h1
    have hn : ‖(((0 : ℂ), (1 : ℂ)) : Plane)‖ = 1 := by simp [Prod.norm_def]
    rw [hn, mul_one] at h1
    have hb : ‖B x - (D x + x)‖ = 0 := by
      have := norm_pos_iff.mpr hyy
      nlinarith [norm_nonneg (B x - (D x + x))]
    exact sub_eq_zero.mp (norm_eq_zero.mp hb)
  have hfun : (fun x => f (x, B x)) =ᶠ[𝓝 0] (fun x => shear f (x, D x)) := by
    filter_upwards [hEq] with x hx
    simp only [shear]
    rw [hx]
  simp only [coeff]
  rw [hfun.iteratedDeriv_eq]

end OMA.Proof_mo_137141

open OMA.Proof_mo_137141 in
theorem OMA.solution : type_of% @OMA.S_mo_137141.main := main_proof
