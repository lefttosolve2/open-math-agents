import OMAStatements.S_arxiv_1803_10224
import Mathlib

namespace OMA.X_arxiv_1803_10224
open Filter Asymptotics
open scoped Topology

theorem alg (q b u : ℂ) (hD : 1 + q * b ≠ 0) (hE : 1 + u ≠ 0)
    (hq : u ^ 2 = 1 - q / (1 + q * b)) :
    (1 - u) / 2 - q / 4 =
      q ^ 2 * ((1 / (1 + q * b)) ^ 2 / (4 * (1 + u) ^ 2) - b / (4 * (1 + q * b))) := by
  have hq' : q = (1 + q * b) * (1 - u ^ 2) := by
    rw [hq]; field_simp; ring
  have key : ∀ a : ℂ, 1 + a ≠ 0 → q = (1 + a) * (1 - u ^ 2) →
      (1 - u) / 2 - q / 4 = q ^ 2 * ((1 / (1 + a)) ^ 2 / (4 * (1 + u) ^ 2)) - q * a / (4 * (1 + a)) := by
    intro a ha h
    subst h
    field_simp
    ring
  rw [key (q * b) hD hq']
  ring

end OMA.X_arxiv_1803_10224

open OMA.X_arxiv_1803_10224 Filter Asymptotics Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_10224.main := by
  intro j A d hd hA hj
  have hA' : Tendsto A (𝓝[≠] (0 : ℂ)) (𝓝 (A 0)) := hA.tendsto.mono_left nhdsWithin_le_nhds
  have hq0 : Tendsto (fun q : ℂ => q) (𝓝[≠] (0 : ℂ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ≠ 0 := self_mem_nhdsWithin
  have haT : Tendsto (fun q => q * A q) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by simpa using hq0.mul hA'
  have hDT : Tendsto (fun q => 1 + q * A q) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).add haT
  have hD : ∀ᶠ q in 𝓝[≠] (0 : ℂ), 1 + q * A q ≠ 0 := hDT.eventually_ne one_ne_zero
  set w : ℂ → ℂ := fun q => q / (1 + q * A q) with hw
  have hwT : Tendsto w (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have := hq0.div hDT one_ne_zero
    rw [zero_div] at this; exact this
  set u : ℂ → ℂ := fun q => (1 - w q) ^ (((2 : ℕ) : ℂ)⁻¹) with hu
  have huT : Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have h1 : Tendsto (fun q => 1 - w q) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hwT
    have := ((continuousAt_cpow_const (b := ((2 : ℕ) : ℂ)⁻¹)
      Complex.one_mem_slitPlane).tendsto).comp h1
    rw [Complex.one_cpow] at this; exact this
  have hu2 : ∀ q, u q ^ 2 = 1 - w q := fun q => Complex.cpow_nat_inv_pow _ two_ne_zero
  have hE : ∀ᶠ q in 𝓝[≠] (0 : ℂ), 1 + u q ≠ 0 := by
    have : Tendsto (fun q => 1 + u q) (𝓝[≠] (0 : ℂ)) (𝓝 (1 + 1)) :=
      (tendsto_const_nhds (x := (1 : ℂ))).add huT
    exact this.eventually_ne (by norm_num)
  have hjw : ∀ᶠ q in 𝓝[≠] (0 : ℂ), j q * w q = d := by
    filter_upwards [hj, hne, hD] with q h1 h2 h3
    rw [h1, hw]
    field_simp
  have hj0 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), j q ≠ 0 := by
    filter_upwards [hjw] with q h1 h2
    rw [h2, zero_mul] at h1; exact hd h1.symm
  set s : ℂ → ℂ := fun q => j q ^ (((2 : ℕ) : ℂ)⁻¹) with hs
  have hs2 : ∀ q, s q ^ 2 = j q := fun q => Complex.cpow_nat_inv_pow _ two_ne_zero
  refine ⟨fun q => (1 - u q) / 2, fun q => s q * u q, s, ?_, ?_, ?_⟩
  · -- big O
    set g : ℂ → ℂ := fun q =>
      (1 / (1 + q * A q)) ^ 2 / (4 * (1 + u q) ^ 2) - A q / (4 * (1 + q * A q)) with hg
    have hgT : Tendsto g (𝓝[≠] (0 : ℂ))
        (𝓝 ((1 / 1) ^ 2 / (4 * (1 + 1) ^ 2) - A 0 / (4 * 1))) := by
      apply Tendsto.sub
      · apply Tendsto.div
        · exact ((tendsto_const_nhds).div hDT one_ne_zero).pow 2
        · exact (tendsto_const_nhds).mul (((tendsto_const_nhds).add huT).pow 2)
        · norm_num
      · exact hA'.div ((tendsto_const_nhds).mul hDT) (by norm_num)
    have hgO : g =O[𝓝[≠] (0 : ℂ)] (fun _ => (1 : ℂ)) := hgT.isBigO_one ℂ
    have hm : (fun q : ℂ => q ^ (2 : ℕ) * g q) =O[𝓝[≠] (0 : ℂ)] (fun q => q ^ (2 : ℕ) * 1) :=
      (isBigO_refl _ _).mul hgO
    simp only [mul_one] at hm
    refine hm.congr' ?_ EventuallyEq.rfl
    filter_upwards [hD, hE] with q h1 h2
    exact (alg q (A q) (u q) h1 h2 (hu2 q)).symm
  · filter_upwards [hD, hE, hjw, hj0] with q h1 h2 h3 h4
    have hs0 : s q ≠ 0 := by
      intro h; apply h4; rw [← hs2 q, h]; ring
    refine ⟨?_, hs2 q, ?_, ?_, ?_⟩
    · rw [mul_pow, hs2 q, hu2 q, ← h3]; ring
    · intro h; apply h2; linear_combination (-2 : ℂ) * h
    · intro h; apply h2
      have : s q * (1 + u q) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hs0
      · exact h'
    · have hx1 : (1 - u q) / 2 - 1 ≠ 0 := by
        intro h; apply h2; linear_combination (-2 : ℂ) * h
      have hrs : s q * u q + s q ≠ 0 := by
        intro h; apply h2
        have : s q * (1 + u q) = 0 := by linear_combination h
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd h' hs0
        · exact h'
      rw [div_eq_div_iff hx1 hrs]
      ring
  · intro y r' s' hy hev
    have hy' : ∀ᶠ q in 𝓝[≠] (0 : ℂ), dist (y q) 0 < 1 / 4 :=
      Metric.tendsto_nhds.mp hy (1 / 4) (by norm_num)
    have hu' : ∀ᶠ q in 𝓝[≠] (0 : ℂ), dist (u q) 1 < 1 / 4 :=
      Metric.tendsto_nhds.mp huT (1 / 4) (by norm_num)
    filter_upwards [hev, hD, hE, hjw, hj0, hy', hu'] with q hq h1 h2 h3 h4 h5 h6
    obtain ⟨e1, e2, e3, e4, e5⟩ := hq
    have hs0 : s' q ≠ 0 := by
      intro h; apply h4; rw [← e2, h]; ring
    have hlin : 2 * y q * s' q = s' q - r' q := by
      rw [div_eq_div_iff e3 e4] at e5
      linear_combination e5
    have hsq : (r' q - s' q * u q) * (r' q + s' q * u q) = 0 := by
      have : r' q ^ 2 = s' q ^ 2 * u q ^ 2 := by
        rw [e1, e2, hu2 q, ← h3]; ring
      linear_combination this
    rcases mul_eq_zero.mp hsq with h | h
    · have : s' q * (2 * y q - (1 - u q)) = 0 := by linear_combination hlin - h
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hs0
      · linear_combination h' / 2
    · exfalso
      have : s' q * (2 * y q - (1 + u q)) = 0 := by linear_combination hlin - h
      rcases mul_eq_zero.mp this with h' | h'
      · exact hs0 h'
      · have hy2 : y q = (1 + u q) / 2 := by linear_combination h' / 2
        rw [dist_zero_right, hy2] at h5
        rw [dist_eq_norm] at h6
        have : (2 : ℝ) ≤ ‖(1 + u q)‖ + ‖u q - 1‖ := by
          have := norm_add_le (1 + u q) (-(u q - 1))
          rw [norm_neg] at this
          have e : 1 + u q + -(u q - 1) = 2 := by ring
          rw [e] at this
          simpa using this
        rw [norm_div] at h5
        simp at h5
        linarith
