import OMAStatements.S_arxiv_2001_01615

open OMA.S_arxiv_2001_01615 Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_01615.main := by
  intro a ε p q
  let S (x : ℝ) := Real.sin (x/2)
  let C (x : ℝ) := Real.cos (x/2)
  let f (x : ℝ) := x/2 - S x*C x
  let g (x : ℝ) := (S x)^2
  let c := (q-p)^2+(topEdge a ε p)^2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hS (x : ℝ) : HasDerivAt S ((C x)/2) x := by
    convert (Real.hasDerivAt_sin (x/2)).comp x ((hasDerivAt_id x).div_const 2) using 1 <;> (first | rfl | ring)
  have hC (x : ℝ) : HasDerivAt C (-(S x)/2) x := by
    convert (Real.hasDerivAt_cos (x/2)).comp x ((hasDerivAt_id x).div_const 2) using 1 <;> (first | rfl | ring)
  have hf (x : ℝ) : HasDerivAt f ((S x)^2) x := by
    have H := ((hasDerivAt_id x).div_const 2).sub ((hS x).mul (hC x))
    change HasDerivAt f (1/2-(C x/2*C x+S x*(-S x/2))) x at H
    convert H using 1
    have e := Real.sin_sq_add_cos_sq (x/2)
    change (S x)^2+(C x)^2 = 1 at e
    nlinarith
  have hg (x : ℝ) : HasDerivAt g (S x*C x) x := by
    convert (hS x).pow 2 using 1 <;> (first | rfl | ring)
  have hne : ∀ᶠ x : ℝ in 𝓝[≠] 0, S x ≠ 0 ∧ C x ≠ 0 := by
    have hi : Ioo (-Real.pi) Real.pi ∈ 𝓝[≠] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
    filter_upwards [hi, self_mem_nhdsWithin] with x hx hx'
    have hx0 : x ≠ 0 := hx'
    have hleft := hx.1
    have hright := hx.2
    constructor
    · dsimp [S]
      rcases lt_or_gt_of_ne hx0 with hn|hn
      · have h := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -(x/2)) (by linarith [Real.pi_pos])
        rw [Real.sin_neg] at h
        linarith
      · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < x/2) (by linarith [Real.pi_pos])).ne'
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩).ne'
  have hf0 : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
    have h := (hf 0).continuousAt.continuousWithinAt (s := {0}ᶜ)
    simpa [ContinuousWithinAt,f,S,C] using h
  have hg0 : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
    have h := (hg 0).continuousAt.continuousWithinAt (s := {0}ᶜ)
    simpa [ContinuousWithinAt,g,S] using h
  have hSC : Tendsto (fun x => S x/C x) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto S (𝓝[≠] 0) (𝓝 0) := by
      simpa [ContinuousWithinAt,S] using (hS 0).continuousAt.continuousWithinAt (s := {0}ᶜ)
    have h2 : Tendsto C (𝓝[≠] 0) (𝓝 1) := by
      simpa [ContinuousWithinAt,C] using (hC 0).continuousAt.continuousWithinAt (s := {0}ᶜ)
    change Tendsto (S/C) _ _
    simpa only [div_one] using h1.div h2 one_ne_zero
  have hfg : Tendsto (fun x => f x / g x) (𝓝[≠] 0) (𝓝 0) := by
    apply HasDerivAt.lhopital_zero_nhdsNE (.of_forall hf) (.of_forall hg)
      (hne.mono fun _ h => mul_ne_zero h.1 h.2) hf0 hg0
    apply hSC.congr'
    exact hne.mono fun x h => by field_simp [h.1,h.2] <;> ring
  constructor
  · have h := hfg.const_mul (c/4)
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [hne] with x hx
    change (c/4)*(f x/g x) = (Real.sqrt c/(2*S x))^2*x/2-c/4*Real.cot (x/2)
    rw [Real.cot_eq_cos_div_sin, div_pow, Real.sq_sqrt hc]
    change (c/4)*(f x/g x) = (c/(2*S x)^2)*x/2 - c/4*(C x/S x)
    unfold f g
    field_simp [hx.1] <;> ring
  · have hC0 : Tendsto C (𝓝[≠] 0) (𝓝 1) := by
      simpa [ContinuousWithinAt,C] using (hC 0).continuousAt.continuousWithinAt (s := {0}ᶜ)
    have hx0 : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h2S (x : ℝ) : HasDerivAt (fun y => 2 * S y) (C x) x := by
      convert (hS x).const_mul 2 using 1 <;> (first | rfl | ring)
    have h2S0 : Tendsto (fun x => 2 * S x) (𝓝[≠] 0) (𝓝 0) := by
      simpa [ContinuousWithinAt,S] using (h2S 0).continuousAt.continuousWithinAt (s := {0}ᶜ)
    have hquot : Tendsto (fun x => x/(2*S x)) (𝓝[≠] 0) (𝓝 1) :=
      HasDerivAt.lhopital_zero_nhdsNE (.of_forall hasDerivAt_id) (.of_forall h2S)
        (hne.mono fun _ h => h.2) hx0 h2S0 (by simpa only [one_div, inv_one] using hC0.inv₀ one_ne_zero)
    have H := hquot.const_mul (Real.sqrt c)
    simp only [mul_one] at H
    apply H.congr'
    filter_upwards with x
    change Real.sqrt c*(x/(2*S x)) = Real.sqrt c/(2*S x)*x
    ring
