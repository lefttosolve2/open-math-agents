import OMAStatements.S_arxiv_2409_07565
import Mathlib

open Filter Topology
open OMA.S_arxiv_2409_07565

theorem oma_p1 {R : Type} [Ring R] [Algebra ℝ R] (tr : R →ₗ[ℝ] ℝ)
    (hc : ∀ U V, tr (U * V) = tr (V * U)) (g : ℝ) (A B : R) :
    doubleAction tr g A B =
      singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A + B)) +
      singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A - B)) := by
  have hs : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs4 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 4 = 1 / 4 := by
    have h : ((Real.sqrt 2)⁻¹ : ℝ) ^ 4 = (((Real.sqrt 2)⁻¹ : ℝ) ^ 2) ^ 2 := by ring
    rw [h, hs]; norm_num
  have e2 : tr ((A + B) ^ 2) + tr ((A - B) ^ 2) = tr (A ^ 2 + B ^ 2) + tr (A ^ 2 + B ^ 2) := by
    rw [← map_add, ← map_add]
    congr 1
    noncomm_ring
  have w : (A + B) ^ 4 + (A - B) ^ 4 = (A ^ 4 + B ^ 4) + (A ^ 4 + B ^ 4) + (A ^ 2 * B ^ 2 + A ^ 2 * B ^ 2)
      + (A * B * A * B + A * B * A * B) + (A * B ^ 2 * A + A * B ^ 2 * A) + (B * A ^ 2 * B + B * A ^ 2 * B)
      + (B * A * B * A + B * A * B * A) + (B ^ 2 * A ^ 2 + B ^ 2 * A ^ 2) := by
    noncomm_ring
  have c1 : tr (A * B ^ 2 * A) = tr (A ^ 2 * B ^ 2) := by
    rw [hc (A * B ^ 2) A, ← mul_assoc, ← pow_two]
  have c2 : tr (B * A ^ 2 * B) = tr (A ^ 2 * B ^ 2) := by
    rw [hc (B * A ^ 2) B, ← mul_assoc, ← pow_two, hc]
  have c3 : tr (B * A * B * A) = tr (A * B * A * B) := by
    rw [hc (B * A * B) A]; simp only [mul_assoc]
  have c4 : tr (B ^ 2 * A ^ 2) = tr (A ^ 2 * B ^ 2) := hc _ _
  have e4 : tr ((A + B) ^ 4) + tr ((A - B) ^ 4) =
      2 * tr (A ^ 4 + B ^ 4) + 8 * tr (A ^ 2 * B ^ 2) + 4 * tr (A * B * A * B) := by
    rw [← map_add, w]
    simp only [map_add, c1, c2, c3, c4]
    ring
  simp only [doubleAction, singleAction, smul_pow, hs, hs4, map_smul, smul_eq_mul]
  linear_combination (-(1 : ℝ) / 4) * e2 - (g / 8) * e4

theorem oma_p2 (g : ℝ) (hg : critical < g) (hg0 : g ≠ 0) :
    freeEnergyDerivative g = (secondMoment g - 1) / (2 * g) := by
  unfold freeEnergyDerivative secondMoment
  dsimp only
  have hpos : 0 < 1 + 24 * g := by unfold critical at hg; linarith
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (1 + 24 * g) := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hpos
  have hs2 : s ^ 2 = 1 + 24 * g := by rw [hs]; exact Real.sq_sqrt hpos.le
  have hgs : g = (s ^ 2 - 1) / 24 := by linarith
  have h1 : s ^ 2 - 1 ≠ 0 := by
    intro h; apply hg0; rw [hgs, h]; simp
  have h2 : 1 + s ≠ 0 := by positivity
  rw [hgs]
  field_simp
  ring

theorem oma_key (h : ℝ) :
    freeEnergyDerivative (critical + h) =
      (-4 * (1 + 3 * (Real.sqrt 24 * Real.sqrt h))) / (1 + Real.sqrt 24 * Real.sqrt h) ^ 3 := by
  unfold freeEnergyDerivative critical
  dsimp only
  have e : (1 : ℝ) + 24 * (-1 / 24 + h) = 24 * h := by ring
  rw [e, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24)]

theorem oma_sqrt_tendsto : Tendsto (fun h : ℝ => Real.sqrt h) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rwa [Real.sqrt_zero] at h

theorem oma_p4 : Tendsto (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4) / Real.sqrt h)
    (𝓝[>] 0) (𝓝 0) := by
  have hsq := oma_sqrt_tendsto
  have h1 : Tendsto (fun h : ℝ => (12 * Real.sqrt 24 ^ 2 * Real.sqrt h +
        4 * Real.sqrt 24 ^ 3 * Real.sqrt h ^ 2) / (1 + Real.sqrt 24 * Real.sqrt h) ^ 3) (𝓝[>] 0)
      (𝓝 ((12 * Real.sqrt 24 ^ 2 * 0 + 4 * Real.sqrt 24 ^ 3 * 0 ^ 2) / (1 + Real.sqrt 24 * 0) ^ 3)) :=
    ((hsq.const_mul _).add ((hsq.pow 2).const_mul _)).div
      (((hsq.const_mul _).const_add 1).pow 3) (by norm_num)
  have e : ((12 * Real.sqrt 24 ^ 2 * 0 + 4 * Real.sqrt 24 ^ 3 * 0 ^ 2) /
      (1 + Real.sqrt 24 * 0) ^ 3 : ℝ) = 0 := by norm_num
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have ht : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hk : 0 < Real.sqrt 24 := Real.sqrt_pos.mpr (by norm_num)
  rw [oma_key h]
  have hd : 1 + Real.sqrt 24 * Real.sqrt h ≠ 0 := by positivity
  field_simp
  ring

theorem oma_key2 (t k h : ℝ) (ht : 0 < t) (hk : 0 < k) (hk2 : k ^ 2 = 24) (hth : t ^ 2 = h) :
    (-(k ^ 3) * (32 + 36 * k * t + 12 * k ^ 2 * t ^ 2)) / (1 + k * t) ^ 3 =
      ((-4 * (1 + 3 * (k * t))) / (1 + k * t) ^ 3 + 4 - 288 * h) / (h * t) := by
  subst hth
  have hd : 1 + k * t ≠ 0 := by positivity
  rw [show (288 : ℝ) = 12 * k ^ 2 by rw [hk2]; norm_num]
  field_simp
  ring

theorem oma_p5 : Tendsto
    (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4 - 288 * h) / (h * Real.sqrt h))
    (𝓝[>] 0) (𝓝 (-768 * Real.sqrt 24)) := by
  have hsq := oma_sqrt_tendsto
  have hk : 0 < Real.sqrt 24 := Real.sqrt_pos.mpr (by norm_num)
  have hk2 : Real.sqrt 24 ^ 2 = 24 := Real.sq_sqrt (by norm_num)
  have h1 : Tendsto (fun h : ℝ => (-(Real.sqrt 24 ^ 3) * (32 + 36 * Real.sqrt 24 * Real.sqrt h +
        12 * Real.sqrt 24 ^ 2 * Real.sqrt h ^ 2)) / (1 + Real.sqrt 24 * Real.sqrt h) ^ 3) (𝓝[>] 0)
      (𝓝 ((-(Real.sqrt 24 ^ 3) * (32 + 36 * Real.sqrt 24 * 0 + 12 * Real.sqrt 24 ^ 2 * 0 ^ 2)) /
        (1 + Real.sqrt 24 * 0) ^ 3)) :=
    ((((hsq.const_mul _).const_add 32).add ((hsq.pow 2).const_mul _)).const_mul _).div
      (((hsq.const_mul _).const_add 1).pow 3) (by norm_num)
  have h3 : Real.sqrt 24 ^ 3 = 24 * Real.sqrt 24 := by rw [pow_succ, hk2]
  have e : ((-(Real.sqrt 24 ^ 3) * (32 + 36 * Real.sqrt 24 * 0 + 12 * Real.sqrt 24 ^ 2 * 0 ^ 2)) /
      (1 + Real.sqrt 24 * 0) ^ 3 : ℝ) = -768 * Real.sqrt 24 := by
    linear_combination (-32 : ℝ) * h3
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have ht : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have ht2 : Real.sqrt h ^ 2 = h := Real.sq_sqrt (le_of_lt hh)
  rw [oma_key h]
  exact oma_key2 (Real.sqrt h) (Real.sqrt 24) h ht hk hk2 ht2

theorem oma_p3 (c d : ℝ)
    (H : Tendsto (fun h : ℝ => (freeEnergyDerivative (critical + h) - c) / Real.sqrt h)
      (𝓝[>] 0) (𝓝 d)) : c = -4 ∧ d = 0 := by
  have h4 := oma_p4
  have hsq := oma_sqrt_tendsto
  have h5 := (H.sub h4).mul hsq
  have h6 : (fun h : ℝ => ((freeEnergyDerivative (critical + h) - c) / Real.sqrt h -
      (freeEnergyDerivative (critical + h) + 4) / Real.sqrt h) * Real.sqrt h)
        =ᶠ[𝓝[>] 0] fun _ => (-c - 4) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have ht : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
    field_simp
    ring
  have h7 := tendsto_nhds_unique (h5.congr' h6) tendsto_const_nhds
  have hc : c = -4 := by
    have h8 : (d - 0) * 0 = -c - 4 := h7
    linarith
  subst hc
  refine ⟨rfl, ?_⟩
  have H' : Tendsto (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4) / Real.sqrt h)
      (𝓝[>] 0) (𝓝 d) := by
    simpa [sub_neg_eq_add] using H
  exact tendsto_nhds_unique H' h4

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_07565.main := by
  refine ⟨?_, ?_, ?_, oma_p4, oma_p5⟩
  · intro R _ _ tr hc g A B
    exact oma_p1 tr hc g A B
  · intro g hg hg0
    exact oma_p2 g hg hg0
  · intro c d H
    exact oma_p3 c d H
