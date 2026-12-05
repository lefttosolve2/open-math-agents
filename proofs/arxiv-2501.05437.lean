import OMAStatements.S_arxiv_2501_05437
import Mathlib

namespace P2501

open Filter Topology

theorem anti (f f' : ℝ → ℝ) (ν c T : ℝ) (hT : 0 < T) (hν : 1 < ν)
    (hd : ∀ t, T ≤ t → HasDerivAt f (f' t) t) (hb : ∀ t, T ≤ t → t ^ ν * f' t ≤ c) :
    AntitoneOn (fun t => f t - c * t ^ (1 - ν) / (1 - ν)) (Set.Ici T) := by
  have hν' : (1 : ℝ) - ν ≠ 0 := by linarith
  have hder : ∀ t, T ≤ t → HasDerivAt (fun t => f t - c * t ^ (1 - ν) / (1 - ν))
      (f' t - c * t ^ (-ν)) t := by
    intro t ht
    have htp : 0 < t := lt_of_lt_of_le hT ht
    have h1 := ((Real.hasDerivAt_rpow_const (p := 1 - ν) (Or.inl htp.ne')).const_mul c).div_const
      (1 - ν)
    refine ((hd t ht).sub h1).congr_deriv ?_
    rw [show (1 : ℝ) - ν - 1 = -ν by ring]
    field_simp
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
    (f' := fun t => f' t - c * t ^ (-ν))
  · intro t ht
    exact (hder t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact (hder t (le_of_lt ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have htp : 0 < t := lt_trans hT ht
    have hp : 0 < t ^ ν := Real.rpow_pos_of_pos htp ν
    rw [Real.rpow_neg htp.le]
    rw [show f' t - c * (t ^ ν)⁻¹ = (t ^ ν * f' t - c) * (t ^ ν)⁻¹ by
      rw [sub_mul, mul_comm (t ^ ν) (f' t), mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hb t (le_of_lt ht)])
      (inv_nonneg.2 hp.le)

theorem tend0 (ν : ℝ) (hν : 1 < ν) (c : ℝ) :
    Tendsto (fun t : ℝ => c * t ^ (1 - ν) / (1 - ν)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t ^ (-(ν - 1))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have h2 := (h.const_mul c).div_const (1 - ν)
  simp only [mul_zero, zero_div, neg_sub] at h2
  exact h2

end P2501

open Filter Topology P2501 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_05437.main := by
  intro f f' ν a hν hd hg
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.mp hd
  have good : ∀ δ > 0, ∃ T, 0 < T ∧ (∀ t, T ≤ t → HasDerivAt f (f' t) t) ∧
      (∀ t, T ≤ t → t ^ ν * f' t ≤ a + δ) ∧ (∀ t, T ≤ t → a - δ ≤ t ^ ν * f' t) := by
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg δ hδ
    refine ⟨max (max N T0) 1, by positivity, fun t ht => hT0 t (by
      have := le_max_right N T0; have := le_max_left (max N T0) 1; linarith), ?_, ?_⟩
    · intro t ht
      have h := hN t (by have := le_max_left N T0; have := le_max_left (max N T0) 1; linarith)
      rw [Real.dist_eq, abs_lt] at h
      linarith [h.2]
    · intro t ht
      have h := hN t (by have := le_max_left N T0; have := le_max_left (max N T0) 1; linarith)
      rw [Real.dist_eq, abs_lt] at h
      linarith [h.1]
  -- upper and lower comparison functions
  have upper : ∀ δ > 0, ∃ T, 0 < T ∧
      AntitoneOn (fun t => f t - (a + δ) * t ^ (1 - ν) / (1 - ν)) (Set.Ici T) ∧
      AntitoneOn (fun t => -f t - (-(a - δ)) * t ^ (1 - ν) / (1 - ν)) (Set.Ici T) := by
    intro δ hδ
    obtain ⟨T, hT, hdT, hu, hl⟩ := good δ hδ
    refine ⟨T, hT, anti f f' ν (a + δ) T hT hν hdT hu,
      anti (fun t => -f t) (fun t => -f' t) ν (-(a - δ)) T hT hν (fun t ht => (hdT t ht).neg)
        (fun t ht => by have := hl t ht; nlinarith)⟩
  -- existence of the limit
  obtain ⟨T1, hT1, hup1, hlo1⟩ := upper 1 one_pos
  let ψ : ℝ → ℝ := fun t => f (max t T1) - (a - 1) * (max t T1) ^ (1 - ν) / (1 - ν)
  have hψmono : Monotone ψ := by
    intro s t hst
    have := hlo1 (Set.mem_Ici.2 (le_max_right s T1)) (Set.mem_Ici.2 (le_max_right t T1))
      (max_le_max hst le_rfl)
    simp only [ψ]
    simp only [neg_mul, sub_neg_eq_add, neg_div] at this
    linarith
  have hψbdd : BddAbove (Set.range ψ) := by
    refine ⟨f T1 - (a + 1) * T1 ^ (1 - ν) / (1 - ν), ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 := hup1 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (le_max_right t T1)) (le_max_right t T1)
    have hu : 0 < (max t T1) ^ (1 - ν) :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le hT1 (le_max_right t T1)) _
    have hneg : (1 : ℝ) - ν < 0 := by linarith
    have h2 : (a + 1) * (max t T1) ^ (1 - ν) / (1 - ν) ≤ (a - 1) * (max t T1) ^ (1 - ν) / (1 - ν) := by
      exact div_le_div_of_nonpos_of_le hneg.le (by nlinarith)
    simp only [ψ]
    simp only at h1
    linarith
  set L := ⨆ t, ψ t with hL
  have hψL : Tendsto ψ atTop (𝓝 L) := tendsto_atTop_ciSup hψmono hψbdd
  have hfL : Tendsto f atTop (𝓝 L) := by
    have h := hψL.add (tend0 ν hν (a - 1))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop T1] with t ht
    simp only [ψ, max_eq_left ht]
    ring
  refine ⟨L, hfL, ?_⟩
  -- the rate
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε * (ν - 1) / 2 := by
    have : 0 < ν - 1 := by linarith
    positivity
  obtain ⟨T, hT, hup, hlo⟩ := upper _ hδ
  set δ := ε * (ν - 1) / 2 with hδdef
  refine ⟨T, fun t ht => ?_⟩
  have htp : 0 < t := lt_of_lt_of_le hT ht
  have hupL : Tendsto (fun t => f t - (a + δ) * t ^ (1 - ν) / (1 - ν)) atTop (𝓝 L) := by
    have h := hfL.sub (tend0 ν hν (a + δ))
    rwa [sub_zero] at h
  have hloL : Tendsto (fun t => -f t - (-(a - δ)) * t ^ (1 - ν) / (1 - ν)) atTop (𝓝 (-L)) := by
    have h := hfL.neg.sub (tend0 ν hν (-(a - δ)))
    rwa [sub_zero] at h
  have h1 : L ≤ f t - (a + δ) * t ^ (1 - ν) / (1 - ν) := by
    refine le_of_tendsto hupL ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hup (Set.mem_Ici.2 ht) (Set.mem_Ici.2 (le_trans ht hs)) hs
  have h2 : -L ≤ -f t - (-(a - δ)) * t ^ (1 - ν) / (1 - ν) := by
    refine le_of_tendsto hloL ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hlo (Set.mem_Ici.2 ht) (Set.mem_Ici.2 (le_trans ht hs)) hs
  have hq : t ^ (ν - 1) * t ^ (1 - ν) = 1 := by
    rw [← Real.rpow_add htp]; norm_num
  have hqp : 0 < t ^ (ν - 1) := Real.rpow_pos_of_pos htp _
  have hneg : (1 : ℝ) - ν ≠ 0 := by linarith
  set u := t ^ (1 - ν)
  set q := t ^ (ν - 1)
  set w := 1 / (1 - ν) with hw
  have hw1 : w * (1 - ν) = 1 := by rw [hw]; field_simp
  have e1 : (a + δ) * u / (1 - ν) = (a + δ) * u * w := by rw [hw]; ring
  have e2 : (-(a - δ)) * u / (1 - ν) = (-(a - δ)) * u * w := by rw [hw]; ring
  have e3 : a / (1 - ν) = a * w := by rw [hw]; ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3, Real.dist_eq, abs_lt]
  have hδw : δ * w = -(ε / 2) := by
    have : δ * w * (1 - ν) = -(ε / 2) * (1 - ν) := by
      rw [mul_assoc, hw1, hδdef]; ring
    exact mul_right_cancel₀ hneg this
  have k1 : q * (f t - L) ≥ q * ((a + δ) * u * w) := by
    apply mul_le_mul_of_nonneg_left _ hqp.le; linarith
  have k2 : q * (f t - L) ≤ q * ((a - δ) * u * w) := by
    apply mul_le_mul_of_nonneg_left _ hqp.le; linarith
  have k3 : q * ((a + δ) * u * w) = a * w + δ * w := by
    rw [show q * ((a + δ) * u * w) = (q * u) * ((a + δ) * w) by ring, hq]; ring
  have k4 : q * ((a - δ) * u * w) = a * w - δ * w := by
    rw [show q * ((a - δ) * u * w) = (q * u) * ((a - δ) * w) by ring, hq]; ring
  constructor <;> linarith
