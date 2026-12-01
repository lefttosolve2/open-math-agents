import OMAStatements.S_arxiv_2001_01615
import Mathlib

namespace OMA.PRadius

open Filter
open scoped Topology

lemma tendsto_inv_sinc_half :
    Tendsto (fun θ : ℝ => (Real.sinc (θ / 2))⁻¹) (𝓝[≠] 0) (𝓝 1) := by
  have h1 : Tendsto (fun θ : ℝ => Real.sinc (θ / 2)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun θ : ℝ => Real.sinc (θ / 2)) :=
      Real.continuous_sinc.comp (continuous_id.div_const 2)
    have := hc.tendsto 0
    simpa [Real.sinc_zero] using this
  have h2 : Tendsto (fun θ : ℝ => (Real.sinc (θ / 2))⁻¹) (𝓝 0) (𝓝 1) := by
    simpa using h1.inv₀ (by norm_num)
  exact tendsto_nhdsWithin_of_tendsto_nhds h2

lemma sin_sub_bound (θ : ℝ) (h : |θ| ≤ 1) : |θ - Real.sin θ| ≤ |θ| ^ 3 := by
  have hb := Real.sin_bound h
  have h0 : 0 ≤ |θ| := abs_nonneg θ
  have h3 : |θ ^ 3 / 6| = |θ| ^ 3 / 6 := by
    rw [abs_div, abs_pow]; norm_num
  have h5 : |θ| ^ 5 ≤ |θ| ^ 3 := by
    have e : |θ| ^ 5 = |θ| ^ 3 * |θ| ^ 2 := by ring
    rw [e]
    have : |θ| ^ 2 ≤ 1 := by nlinarith
    nlinarith [pow_nonneg h0 3]
  calc |θ - Real.sin θ| = |(Real.sin θ - (θ - θ ^ 3 / 6)) + (-(θ ^ 3 / 6))| := by
        rw [← abs_neg]; congr 1; ring
    _ ≤ |Real.sin θ - (θ - θ ^ 3 / 6)| + |-(θ ^ 3 / 6)| := abs_add_le _ _
    _ ≤ |θ| ^ 5 / 100 + |θ| ^ 3 / 6 := by rw [abs_neg, h3]; linarith
    _ ≤ |θ| ^ 3 := by nlinarith [pow_nonneg h0 3]

lemma tendsto_sub_sin_div_sq :
    Tendsto (fun θ : ℝ => (θ - Real.sin θ) / θ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have hlim : Tendsto (fun θ : ℝ => |θ|) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun θ : ℝ => |θ|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0:ℝ))
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  apply squeeze_zero_norm' _ hlim
  have hI : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hI] with θ hθ hθI
  have hθ' : θ ≠ 0 := hθ
  have hab : |θ| ≤ 1 := abs_le.mpr ⟨hθI.1.le, hθI.2.le⟩
  have hb := sin_sub_bound θ hab
  have hpos : 0 < θ ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have e : |θ| * θ ^ 2 = |θ| ^ 3 := by
    rw [← sq_abs θ]; ring
  rw [e]
  exact hb

end OMA.PRadius

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_01615.main := by
  intro a ε p q
  set S := (q - p) ^ 2 + (OMA.S_arxiv_2001_01615.topEdge a ε p) ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  have hsq : (√S) ^ 2 = S := Real.sq_sqrt hS0
  constructor
  · have hlim : Tendsto (fun θ : ℝ => S / 2 * ((Real.sinc (θ / 2))⁻¹) ^ 2 *
        ((θ - Real.sin θ) / θ ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
      have := ((OMA.PRadius.tendsto_inv_sinc_half.pow 2).const_mul (S / 2)).mul
        OMA.PRadius.tendsto_sub_sin_div_sq
      simpa using this
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθ' : θ ≠ 0 := hθ
    have hx : θ / 2 ≠ 0 := div_ne_zero hθ' two_ne_zero
    rw [Real.sinc_of_ne_zero hx]
    simp only [OMA.S_arxiv_2001_01615.radius, Real.cot_eq_cos_div_sin]
    rw [← hS]
    have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      rw [← Real.sin_two_mul]; ring_nf
    rw [h2, div_pow, hsq]
    by_cases hs : Real.sin (θ / 2) = 0
    · simp [hs]
    · field_simp
      ring
  · have hlim : Tendsto (fun θ : ℝ => √S * (Real.sinc (θ / 2))⁻¹) (𝓝[≠] 0) (𝓝 (√S)) := by
      simpa using OMA.PRadius.tendsto_inv_sinc_half.const_mul (√S)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθ' : θ ≠ 0 := hθ
    have hx : θ / 2 ≠ 0 := div_ne_zero hθ' two_ne_zero
    rw [Real.sinc_of_ne_zero hx]
    simp only [OMA.S_arxiv_2001_01615.radius]
    rw [← hS, inv_div]
    ring
