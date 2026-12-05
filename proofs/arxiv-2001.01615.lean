import OMAStatements.S_arxiv_2001_01615
import Mathlib

/-!
With u = θ / 2 and c the chord length, radius * θ = c / sinc u, and the first expression equals
c² / 4 * (1 / sinc u)² * (u - sin u cos u) / u². Since sinc is continuous with sinc 0 = 1 and
|u - sin u cos u| = |2u - sin 2u| / 2 ≤ 4 |u|³ near 0 (Taylor bound for sin), both limits follow.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2001_01615.main := by
  intro a ε p q
  simp only [OMA.S_arxiv_2001_01615.radius]
  have hS0 : 0 ≤ (q - p) ^ 2 + (OMA.S_arxiv_2001_01615.topEdge a ε p) ^ 2 := by positivity
  generalize (q - p) ^ 2 + (OMA.S_arxiv_2001_01615.topEdge a ε p) ^ 2 = S at hS0 ⊢
  have hc2 : √S ^ 2 = S := Real.sq_sqrt hS0
  generalize √S = c at hc2 ⊢
  have bound : ∀ u : ℝ, |u| ≤ 1 / 2 →
      |(u - Real.sin u * Real.cos u) / u ^ 2| ≤ 4 * |u| := by
    intro u hu
    rcases eq_or_ne u 0 with h0 | h0
    · subst h0
      simp
    have hv : |2 * u| ≤ 1 := by rw [abs_mul, abs_two]; linarith
    have hsb := abs_le.mp (Real.sin_bound hv)
    rw [Real.sin_two_mul, abs_mul, abs_two] at hsb
    have hb0 : 0 ≤ |u| := abs_nonneg u
    have h53 : (2 * |u|) ^ 5 ≤ (2 * |u|) ^ 3 :=
      pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
    have hu3 := abs_le.mp (show |u ^ 3| ≤ |u| ^ 3 by rw [abs_pow])
    have hnum : |u - Real.sin u * Real.cos u| ≤ 4 * |u| ^ 3 := by
      rw [abs_le]
      have h3 : 0 ≤ |u| ^ 3 := by positivity
      constructor <;> nlinarith
    have hu2 : 0 < u ^ 2 := by positivity
    rw [abs_div, abs_of_pos hu2, div_le_iff₀ hu2]
    have e : |u| ^ 3 = |u| * u ^ 2 := by rw [← sq_abs u]; ring
    rw [e] at hnum
    linarith
  have hlim_h : Tendsto (fun u : ℝ => (u - Real.sin u * Real.cos u) / u ^ 2) (𝓝 0) (𝓝 0) := by
    have h4 : Tendsto (fun u : ℝ => 4 * |u|) (𝓝 0) (𝓝 0) := by
      have h := (continuous_abs.tendsto (0 : ℝ)).const_mul (4 : ℝ)
      simpa using h
    apply squeeze_zero_norm' _ h4
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
    rw [Real.norm_eq_abs]
    exact bound u hu.le
  have hu : Tendsto (fun θ : ℝ => θ / 2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).div_const (2 : ℝ)
  have hsinc : Tendsto (fun θ : ℝ => Real.sinc (θ / 2)) (𝓝 0) (𝓝 1) :=
    (Real.continuous_sinc.tendsto' 0 1 Real.sinc_zero).comp hu
  have hF : Tendsto (fun θ : ℝ => S / 4 * (1 / Real.sinc (θ / 2)) ^ 2 *
      ((θ / 2 - Real.sin (θ / 2) * Real.cos (θ / 2)) / (θ / 2) ^ 2)) (𝓝 0)
      (𝓝 (S / 4 * (1 / 1) ^ 2 * 0)) :=
    (tendsto_const_nhds.mul ((tendsto_const_nhds.div hsinc one_ne_zero).pow 2)).mul
      (hlim_h.comp hu)
  have e0 : S / 4 * (1 / 1) ^ 2 * (0 : ℝ) = 0 := by ring
  rw [e0] at hF
  have hG : Tendsto (fun θ : ℝ => c / Real.sinc (θ / 2)) (𝓝 0) (𝓝 (c / 1)) :=
    tendsto_const_nhds.div hsinc one_ne_zero
  rw [div_one] at hG
  have hev : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), θ ≠ 0 ∧ Real.sinc (θ / 2) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hsinc.eventually_ne one_ne_zero)] with θ hθ hs
    exact ⟨hθ, hs⟩
  constructor
  · refine Tendsto.congr' ?_ (hF.mono_left nhdsWithin_le_nhds)
    filter_upwards [hev] with θ hθ
    obtain ⟨hθ0, hs⟩ := hθ
    have hu0 : θ / 2 ≠ 0 := div_ne_zero hθ0 two_ne_zero
    rw [Real.sinc_of_ne_zero hu0] at hs ⊢
    have hsin : Real.sin (θ / 2) ≠ 0 := fun h => hs (by rw [h, zero_div])
    rw [Real.cot_eq_cos_div_sin, div_pow c, hc2]
    field_simp
    ring
  · refine Tendsto.congr' ?_ (hG.mono_left nhdsWithin_le_nhds)
    filter_upwards [hev] with θ hθ
    obtain ⟨hθ0, hs⟩ := hθ
    have hu0 : θ / 2 ≠ 0 := div_ne_zero hθ0 two_ne_zero
    rw [Real.sinc_of_ne_zero hu0] at hs ⊢
    have hsin : Real.sin (θ / 2) ≠ 0 := fun h => hs (by rw [h, zero_div])
    field_simp
