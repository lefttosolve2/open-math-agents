import OMAStatements.S_arxiv_2001_01615
import Mathlib

open Filter
open scoped Topology

namespace OMA.S_arxiv_2001_01615

lemma near (θ : ℝ) (h0 : θ ≠ 0) (hπ : |θ| ≤ Real.pi) :
    Real.sin (θ / 2) ≠ 0 ∧ |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
  have hx : |θ / 2| ≤ Real.pi / 2 := by rw [abs_div, abs_two]; linarith
  have h := Real.mul_abs_le_abs_sin hx
  have hpos : 0 < |θ| := abs_pos.mpr h0
  have e : 2 / Real.pi * |θ / 2| = |θ| / Real.pi := by
    rw [abs_div, abs_two]; field_simp
  rw [e] at h
  refine ⟨fun hs => ?_, h⟩
  rw [hs, abs_zero] at h
  have : 0 < |θ| / Real.pi := div_pos hpos Real.pi_pos
  linarith

lemma ev_near : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), θ ≠ 0 ∧ |θ| ≤ Real.pi := by
  have h1 : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), θ ≠ 0 := self_mem_nhdsWithin
  have h2 : ∀ᶠ θ in 𝓝 (0 : ℝ), |θ| ≤ Real.pi := by
    have := (continuous_abs.tendsto (0 : ℝ))
    rw [abs_zero] at this
    exact this.eventually (eventually_le_nhds Real.pi_pos)
  exact h1.and (nhdsWithin_le_nhds h2)

lemma bound_tends (c : ℝ) (k : ℕ) (hk : 0 < k) :
    Tendsto (fun θ : ℝ => c * |θ| ^ k) (𝓝[≠] 0) (𝓝 0) := by
  have : Tendsto (fun θ : ℝ => c * |θ| ^ k) (𝓝 0) (𝓝 (c * |(0:ℝ)| ^ k)) :=
    ((continuous_const.mul (continuous_abs.pow k))).tendsto 0
  rw [abs_zero, zero_pow hk.ne', mul_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

end OMA.S_arxiv_2001_01615

open Filter OMA.S_arxiv_2001_01615 in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2001_01615.main := by
  intro a ε p q
  set Q := (q - p) ^ 2 + (topEdge a ε p) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set R := √Q with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRR : R ^ 2 = Q := Real.sq_sqrt hQ0
  constructor
  · refine squeeze_zero_norm' ?_ (bound_tends (Q * Real.pi ^ 2 / 48) 1 one_pos)
    filter_upwards [ev_near] with θ ⟨h0, hπ⟩
    obtain ⟨hs, hsb⟩ := near θ h0 hπ
    set x := θ / 2 with hx
    have hθ : θ = 2 * x := by rw [hx]; ring
    have key : radius a ε p q θ ^ 2 * θ / 2 - Q / 4 * Real.cot x =
        Q / 8 * ((2 * x - Real.sin (2 * x)) / Real.sin x ^ 2) := by
      unfold radius
      rw [← hQ, ← hR, Real.cot_eq_cos_div_sin, Real.sin_two_mul, ← hx, div_pow, mul_pow, hRR, hθ]
      field_simp
      ring
    rw [key, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Q / 8), abs_div]
    have hnum : |2 * x - Real.sin (2 * x)| ≤ |2 * x| ^ 3 / 6 := Real.abs_sub_sin_le _
    have hspos : 0 < |Real.sin x| := abs_pos.mpr hs
    have hden : |Real.sin x ^ 2| = |Real.sin x| ^ 2 := by rw [abs_pow]
    rw [hden]
    have hθx : |θ| = 2 * |x| := by rw [hθ, abs_mul, abs_two]
    rw [hθx] at hsb ⊢
    have hxpos : 0 < |x| := by
      have : 0 < |θ| := abs_pos.mpr h0
      linarith
    rw [abs_mul, abs_two] at hnum
    have hsb2 : (2 * |x| / Real.pi) ^ 2 ≤ |Real.sin x| ^ 2 := by
      have : 0 ≤ 2 * |x| / Real.pi := by positivity
      nlinarith
    have hfrac : |2 * x - Real.sin (2 * x)| / |Real.sin x| ^ 2 ≤
        ((2 * |x|) ^ 3 / 6) / (2 * |x| / Real.pi) ^ 2 :=
      div_le_div₀ (by positivity) hnum (by positivity) hsb2
    have e : ((2 * |x|) ^ 3 / 6) / (2 * |x| / Real.pi) ^ 2 = Real.pi ^ 2 * |x| / 3 := by
      field_simp; ring
    rw [e] at hfrac
    calc Q / 8 * (|2 * x - Real.sin (2 * x)| / |Real.sin x| ^ 2)
        ≤ Q / 8 * (Real.pi ^ 2 * |x| / 3) := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = Q * Real.pi ^ 2 / 48 * (2 * |x|) ^ 1 := by ring
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ (bound_tends (R * Real.pi / 48) 2 two_pos)
    filter_upwards [ev_near] with θ ⟨h0, hπ⟩
    obtain ⟨hs, hsb⟩ := near θ h0 hπ
    set x := θ / 2 with hx
    have hθ : θ = 2 * x := by rw [hx]; ring
    have key : radius a ε p q θ * θ - R = R * ((x - Real.sin x) / Real.sin x) := by
      unfold radius
      rw [← hQ, ← hR, ← hx, hθ]
      field_simp
    rw [norm_norm, key, Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hR0]
    have hnum : |x - Real.sin x| ≤ |x| ^ 3 / 6 := Real.abs_sub_sin_le _
    have hθx : |θ| = 2 * |x| := by rw [hθ, abs_mul, abs_two]
    rw [hθx] at hsb ⊢
    have hxpos : 0 < |x| := by
      have : 0 < |θ| := abs_pos.mpr h0
      linarith
    have hfrac : |x - Real.sin x| / |Real.sin x| ≤ (|x| ^ 3 / 6) / (2 * |x| / Real.pi) :=
      div_le_div₀ (by positivity) hnum (by positivity) hsb
    have e : (|x| ^ 3 / 6) / (2 * |x| / Real.pi) = Real.pi * |x| ^ 2 / 12 := by
      field_simp; ring
    rw [e] at hfrac
    calc R * (|x - Real.sin x| / |Real.sin x|) ≤ R * (Real.pi * |x| ^ 2 / 12) :=
          mul_le_mul_of_nonneg_left hfrac hR0
      _ = R * Real.pi / 48 * (2 * |x|) ^ 2 := by ring
