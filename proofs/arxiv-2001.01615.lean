import OMAStatements.S_arxiv_2001_01615
import Mathlib

open Filter Topology
open OMA.S_arxiv_2001_01615

theorem OMA.hs (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => Real.sin (θ / 2)) (Real.cos (θ / 2) * (1 / 2)) θ :=
  ((hasDerivAt_id θ).div_const 2).sin

theorem OMA.hc (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => Real.cos (θ / 2)) (-Real.sin (θ / 2) * (1 / 2)) θ :=
  ((hasDerivAt_id θ).div_const 2).cos

theorem OMA.lim1 : Tendsto (fun θ : ℝ => (θ / 2 - Real.sin (θ / 2) * Real.cos (θ / 2)) /
    (Real.sin (θ / 2) * Real.sin (θ / 2))) (𝓝[≠] 0) (𝓝 0) := by
  have hsin : ∀ᶠ θ : ℝ in 𝓝[≠] 0, Real.sin (θ / 2) ≠ 0 :=
    (OMA.hs 0).eventually_ne (by norm_num)
  have hcos : ∀ᶠ θ : ℝ in 𝓝[≠] 0, Real.cos (θ / 2) ≠ 0 := by
    have hca : ContinuousAt (fun θ : ℝ => Real.cos (θ / 2)) 0 := (OMA.hc 0).continuousAt
    exact (hca.eventually_ne (by norm_num)).filter_mono nhdsWithin_le_nhds
  apply HasDerivAt.lhopital_zero_nhdsNE (f' := fun θ => Real.sin (θ / 2) * Real.sin (θ / 2))
    (g' := fun θ => Real.sin (θ / 2) * Real.cos (θ / 2))
  · refine Eventually.of_forall (fun θ => ?_)
    have h := ((hasDerivAt_id θ).div_const 2).sub ((OMA.hs θ).mul (OMA.hc θ))
    refine h.congr_deriv ?_
    show _ = Real.sin (θ / 2) * Real.sin (θ / 2)
    linear_combination (-1/2) * Real.sin_sq_add_cos_sq (θ / 2)
  · refine Eventually.of_forall (fun θ => ?_)
    have h := (OMA.hs θ).mul (OMA.hs θ)
    refine h.congr_deriv ?_
    show _ = Real.sin (θ / 2) * Real.cos (θ / 2)
    ring
  · filter_upwards [hsin, hcos] with θ h1 h2
    exact mul_ne_zero h1 h2
  · have h := ((hasDerivAt_id (0:ℝ)).div_const 2).sub ((OMA.hs 0).mul (OMA.hc 0))
    have h2 : Tendsto (fun θ : ℝ => θ / 2 - Real.sin (θ / 2) * Real.cos (θ / 2)) (𝓝[≠] 0)
        (𝓝 (0 / 2 - Real.sin (0 / 2) * Real.cos (0 / 2))) :=
      h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h2
  · have h := (OMA.hs 0).mul (OMA.hs 0)
    have h2 : Tendsto (fun θ : ℝ => Real.sin (θ / 2) * Real.sin (θ / 2)) (𝓝[≠] 0)
        (𝓝 (Real.sin (0 / 2) * Real.sin (0 / 2))) :=
      h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h2
  · have h1 : Tendsto (fun θ : ℝ => Real.sin (θ / 2) / Real.cos (θ / 2)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun θ : ℝ => Real.sin (θ / 2) / Real.cos (θ / 2)) 0 :=
        (OMA.hs 0).continuousAt.div (OMA.hc 0).continuousAt (by norm_num)
      have h2 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using h2
    refine h1.congr' ?_
    filter_upwards [hsin] with θ hθ
    show Real.sin (θ / 2) / Real.cos (θ / 2) =
      Real.sin (θ / 2) * Real.sin (θ / 2) / (Real.sin (θ / 2) * Real.cos (θ / 2))
    rw [mul_div_mul_left _ _ hθ]

theorem OMA.lim2 : Tendsto (fun θ : ℝ => θ / (2 * Real.sin (θ / 2))) (𝓝[≠] 0) (𝓝 1) := by
  have hcos : ∀ᶠ θ : ℝ in 𝓝 0, Real.cos (θ / 2) ≠ 0 := by
    have hca : ContinuousAt (fun θ : ℝ => Real.cos (θ / 2)) 0 := (OMA.hc 0).continuousAt
    exact hca.eventually_ne (by norm_num)
  apply HasDerivAt.lhopital_zero_nhds (f' := fun _ => 1) (g' := fun θ => Real.cos (θ / 2))
  · exact Eventually.of_forall (fun θ => hasDerivAt_id θ)
  · refine Eventually.of_forall (fun θ => ?_)
    have h := (OMA.hs θ).const_mul 2
    refine h.congr_deriv ?_
    show _ = Real.cos (θ / 2)
    ring
  · exact hcos
  · exact tendsto_id
  · have h := ((OMA.hs 0).const_mul 2).continuousAt.tendsto
    simpa using h
  · have hc : ContinuousAt (fun θ : ℝ => (1:ℝ) / Real.cos (θ / 2)) 0 :=
      continuousAt_const.div (OMA.hc 0).continuousAt (by norm_num)
    have h2 := hc.tendsto
    simpa using h2

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_01615.main := by
  intro a ε p q
  have hS : 0 ≤ (q - p) ^ 2 + (topEdge a ε p) ^ 2 := by positivity
  unfold radius
  generalize (q - p) ^ 2 + (topEdge a ε p) ^ 2 = S at hS ⊢
  constructor
  · have hsin : ∀ᶠ θ : ℝ in 𝓝[≠] 0, Real.sin (θ / 2) ≠ 0 :=
      (OMA.hs 0).eventually_ne (by norm_num)
    have h := OMA.lim1.const_mul (S / 4)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hsin] with θ hθ
    rw [div_pow, Real.sq_sqrt hS, Real.cot_eq_cos_div_sin]
    field_simp
    ring
  · have h := OMA.lim2.const_mul (√S)
    rw [mul_one] at h
    refine h.congr' (Eventually.of_forall (fun θ => ?_))
    show √S * (θ / (2 * Real.sin (θ / 2))) = √S / (2 * Real.sin (θ / 2)) * θ
    ring
