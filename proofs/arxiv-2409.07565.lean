import OMAStatements.S_arxiv_2409_07565
import Mathlib

open Filter Topology OMA.S_arxiv_2409_07565

theorem p1 {R : Type} [Ring R] [Algebra ℝ R] (tr : R →ₗ[ℝ] ℝ)
    (htr : ∀ U V, tr (U * V) = tr (V * U)) (g : ℝ) (A B : R) :
    doubleAction tr g A B =
      singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A + B)) +
      singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A - B)) := by
  unfold doubleAction singleAction
  set s : ℝ := (Real.sqrt 2)⁻¹ with hs
  have hs2 : s ^ 2 = 1 / 2 := by
    rw [hs, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs4 : s ^ 4 = 1 / 4 := by linear_combination (s ^ 2 + 1 / 2) * hs2
  simp only [smul_pow, map_smul, smul_eq_mul]
  rw [hs2, hs4]
  have H2 : tr ((A + B) ^ 2) + tr ((A - B) ^ 2) = 2 * tr (A ^ 2 + B ^ 2) := by
    rw [← map_add, show (A + B) ^ 2 + (A - B) ^ 2 = (2 : ℝ) • (A ^ 2 + B ^ 2) by
      rw [two_smul]; noncomm_ring, map_smul, smul_eq_mul]
  have c1 : tr (A * A * B * B) = tr (A ^ 2 * B ^ 2) := by congr 1; noncomm_ring
  have c2 : tr (A * B * B * A) = tr (A ^ 2 * B ^ 2) := by
    rw [show A * B * B * A = A * (B * B * A) by noncomm_ring, htr,
      show B * B * A * A = B ^ 2 * A ^ 2 by noncomm_ring, htr]
  have c3 : tr (B * A * A * B) = tr (A ^ 2 * B ^ 2) := by
    rw [show B * A * A * B = B * (A * A * B) by noncomm_ring, htr, c1]
  have c4 : tr (B * B * A * A) = tr (A ^ 2 * B ^ 2) := by
    rw [show B * B * A * A = B ^ 2 * A ^ 2 by noncomm_ring, htr]
  have c5 : tr (B * A * B * A) = tr (A * B * A * B) := by
    rw [show B * A * B * A = B * (A * B * A) by noncomm_ring, htr]
  have H4 : tr ((A + B) ^ 4) + tr ((A - B) ^ 4) =
      2 * tr (A ^ 4 + B ^ 4) + 8 * tr (A ^ 2 * B ^ 2) + 4 * tr (A * B * A * B) := by
    rw [← map_add, show (A + B) ^ 4 + (A - B) ^ 4 = (2 : ℝ) • (A ^ 4 + B ^ 4) +
      (2 : ℝ) • (A * A * B * B) + (2 : ℝ) • (A * B * A * B) + (2 : ℝ) • (A * B * B * A) +
      (2 : ℝ) • (B * A * A * B) + (2 : ℝ) • (B * A * B * A) + (2 : ℝ) • (B * B * A * A) by
      simp only [two_smul]; noncomm_ring]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [c1, c2, c3, c4, c5]
    ring
  linear_combination (-1 / 4 : ℝ) * H2 - (g / 8) * H4

theorem p2 (g : ℝ) (hg : critical < g) (hg0 : g ≠ 0) :
    freeEnergyDerivative g = (secondMoment g - 1) / (2 * g) := by
  unfold critical at hg
  simp only [freeEnergyDerivative, secondMoment]
  set s := Real.sqrt (1 + 24 * g) with hs
  have hs2 : s ^ 2 = 1 + 24 * g := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hg' : g = (s ^ 2 - 1) / 24 := by linarith
  have h1 : (1 + s) ≠ 0 := by linarith
  have h3 : (s ^ 2 - 1) ≠ 0 := by intro h; apply hg0; linarith
  rw [hg']
  field_simp
  ring

theorem hu : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) :=
  (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds

theorem hF (h : ℝ) : freeEnergyDerivative (critical + h) =
    -4 * (1 + 3 * (Real.sqrt 24 * Real.sqrt h)) / (1 + Real.sqrt 24 * Real.sqrt h) ^ 3 := by
  simp only [freeEnergyDerivative, critical]
  rw [show 1 + 24 * (-1 / 24 + h) = 24 * h by ring, Real.sqrt_mul (by norm_num)]

theorem L {G S : ℝ → ℝ} {v : ℝ} (hG : ContinuousAt G 0) (hv : G 0 = v)
    (h : ∀ h : ℝ, 0 < h → G (Real.sqrt h) = S h) : Tendsto S (𝓝[>] 0) (𝓝 v) := by
  have := hG.tendsto.comp hu
  rw [hv] at this
  exact this.congr' (by filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) using h x hx)

theorem p4 : Tendsto (fun h : ℝ =>
    (freeEnergyDerivative (critical + h) + 4) / Real.sqrt h) (𝓝[>] 0) (𝓝 0) := by
  set k := Real.sqrt 24 with hk
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  refine L (G := fun y => 4 * k ^ 2 * y * (3 + k * y) / (1 + k * y) ^ 3)
    (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)) (by ring) fun h hh => ?_
  rw [hF, ← hk]
  have hy0 := Real.sqrt_pos.mpr hh
  have h1 : (1 + k * Real.sqrt h) ≠ 0 := by nlinarith
  field_simp
  ring

theorem p5 : Tendsto (fun h : ℝ =>
    (freeEnergyDerivative (critical + h) + 4 - 288 * h) / (h * Real.sqrt h)) (𝓝[>] 0)
    (𝓝 (-768 * Real.sqrt 24)) := by
  set k := Real.sqrt 24 with hk
  have hk2 : k ^ 2 = 24 := Real.sq_sqrt (by norm_num)
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  refine L (G := fun y => 4 * k ^ 3 * (-8 - 9 * (k * y) - 3 * (k * y) ^ 2) / (1 + k * y) ^ 3)
    (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp))
    (by linear_combination (-32 * k) * hk2) fun h hh => ?_
  rw [hF, ← hk]
  have hyh : h = (Real.sqrt h) ^ 2 := (Real.sq_sqrt hh.le).symm
  set y := Real.sqrt h with hy
  have hy0 : 0 < y := Real.sqrt_pos.mpr hh
  rw [hyh]
  have h1 : (1 + k * y) ≠ 0 := by nlinarith
  have e288 : (288 : ℝ) = 12 * k ^ 2 := by rw [hk2]; norm_num
  rw [e288]
  field_simp
  ring

theorem T (c d : ℝ) (hcd : Tendsto (fun h : ℝ =>
    (freeEnergyDerivative (critical + h) - c) / Real.sqrt h) (𝓝[>] 0) (𝓝 d)) :
    Tendsto (fun h : ℝ => freeEnergyDerivative (critical + h)) (𝓝[>] 0) (𝓝 c) := by
  have := (hcd.mul hu).add_const c
  rw [mul_zero, zero_add] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hy0 := Real.sqrt_pos.mpr hh
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_07565.main :=
  ⟨@p1, p2, fun c d hcd => by
    have hc : c = -4 := tendsto_nhds_unique (T c d hcd) (T (-4) 0 (by simpa using p4))
    subst hc
    exact ⟨rfl, tendsto_nhds_unique (by simpa using hcd) p4⟩, p4, p5⟩
