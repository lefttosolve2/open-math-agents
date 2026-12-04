import OMAStatements.S_arxiv_2409_07565

namespace OMA.X_arxiv_2409_07565
open OMA.S_arxiv_2409_07565

theorem part1 {R : Type} [Ring R] [Algebra ℝ R] (tr : R →ₗ[ℝ] ℝ)
    (hc : ∀ U V, tr (U * V) = tr (V * U)) (g : ℝ) (A B : R) :
    doubleAction tr g A B =
      singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A + B)) +
      singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A - B)) := by
  unfold doubleAction singleAction
  set c := (Real.sqrt 2)⁻¹
  have hc2 : c ^ 2 = 1 / 2 := by
    simp only [c, inv_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]; norm_num
  have hc4 : c ^ 4 = 1 / 4 := by
    rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]; norm_num
  have e2 : (A + B) ^ 2 + (A - B) ^ 2 = (2 : ℝ) • (A ^ 2 + B ^ 2) := by
    rw [two_smul]; noncomm_ring
  have e4 : (A + B) ^ 4 + (A - B) ^ 4 = (2 : ℝ) • (A ^ 4 + B ^ 4 + A * A * B * B + A * B * A * B
      + A * B * B * A + B * A * A * B + B * A * B * A + B * B * A * A) := by
    rw [two_smul]; noncomm_ring
  rw [smul_pow, smul_pow, smul_pow, smul_pow, map_smul, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hc2, hc4]
  have t2 : tr ((A + B) ^ 2) + tr ((A - B) ^ 2) = 2 * tr (A ^ 2 + B ^ 2) := by
    rw [← map_add, e2, map_smul, smul_eq_mul]
  have t4 : tr ((A + B) ^ 4) + tr ((A - B) ^ 4) = 2 * (tr (A ^ 4 + B ^ 4) + 4 * tr (A ^ 2 * B ^ 2)
      + 2 * tr (A * B * A * B)) := by
    rw [← map_add, e4, map_smul, smul_eq_mul]
    simp only [map_add]
    have a1 : tr (A * A * B * B) = tr (A ^ 2 * B ^ 2) := by rw [sq, sq]; simp only [mul_assoc]
    have a4 : tr (B * B * A * A) = tr (A ^ 2 * B ^ 2) := by
      rw [show B * B * A * A = (B * B) * (A * A) by simp only [mul_assoc], hc, ← a1]
      simp only [mul_assoc]
    have a2 : tr (A * B * B * A) = tr (A ^ 2 * B ^ 2) := by
      rw [show A * B * B * A = A * (B * B * A) by simp only [mul_assoc], hc]; exact a4
    have a3 : tr (B * A * A * B) = tr (A ^ 2 * B ^ 2) := by
      rw [show B * A * A * B = B * (A * A * B) by simp only [mul_assoc], hc]; exact a1
    have a5 : tr (B * A * B * A) = tr (A * B * A * B) := by
      rw [show B * A * B * A = B * (A * B * A) by simp only [mul_assoc], hc]
    rw [a1, a2, a3, a4, a5]
    ring
  have hA : tr (A ^ 2 + B ^ 2) = tr (A ^ 2) + tr (B ^ 2) := map_add _ _ _
  have hA4 : tr (A ^ 4 + B ^ 4) = tr (A ^ 4) + tr (B ^ 4) := map_add _ _ _
  rw [hA4] at t4 ⊢
  rw [hA] at t2 ⊢
  linear_combination (-1 / 4 : ℝ) * t2 + (-g / 8 : ℝ) * t4


theorem part2 (g : ℝ) (hg : critical < g) (hg0 : g ≠ 0) :
    freeEnergyDerivative g = (secondMoment g - 1) / (2 * g) := by
  unfold critical at hg
  unfold freeEnergyDerivative secondMoment
  dsimp only
  have hpos : 0 < 1 + 24 * g := by linarith
  set s := Real.sqrt (1 + 24 * g) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hpos
  have hs2 : s ^ 2 = 1 + 24 * g := Real.sq_sqrt hpos.le
  have hs1 : s ≠ 1 := by
    intro h; rw [h] at hs2; apply hg0; linarith
  have h1s : (1 + s) ≠ 0 := by linarith
  have hsm : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h2g : 2 * g = (s - 1) * (s + 1) / 12 := by nlinarith
  rw [h2g]
  field_simp
  ring

open Filter Topology

noncomputable def k : ℝ := Real.sqrt 24

theorem k_sq : k ^ 2 = 24 := Real.sq_sqrt (by norm_num)

theorem F_eq (h : ℝ) (hh : 0 < h) :
    freeEnergyDerivative (critical + h) =
      -4 * (1 + 3 * (k * Real.sqrt h)) / (1 + k * Real.sqrt h) ^ 3 := by
  unfold freeEnergyDerivative critical k
  dsimp only
  rw [show 1 + 24 * (-1 / 24 + h) = 24 * h by ring, Real.sqrt_mul (by norm_num)]

theorem tendsto_sqrt_zero : Tendsto (fun h : ℝ => Real.sqrt h) (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  simpa using this

theorem comp_tendsto (φ : ℝ → ℝ) (hφ : ContinuousAt φ 0) :
    Tendsto (fun h : ℝ => φ (Real.sqrt h)) (𝓝[>] 0) (𝓝 (φ 0)) :=
  hφ.tendsto.comp tendsto_sqrt_zero

theorem eventually_pos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin

theorem part4 : Tendsto (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4) / Real.sqrt h)
    (𝓝[>] 0) (𝓝 0) := by
  let φ : ℝ → ℝ := fun u => 4 * (3 * k ^ 2 * u + k ^ 3 * u ^ 2) / (1 + k * u) ^ 3
  have hφ : ContinuousAt φ 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp
  have h0 : φ 0 = 0 := by simp [φ]
  have ht := comp_tendsto φ hφ
  rw [h0] at ht
  apply ht.congr'
  filter_upwards [eventually_pos] with h hh
  rw [F_eq h hh]
  have hu : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hd : (1 + k * Real.sqrt h) ≠ 0 := by positivity
  simp only [φ]
  field_simp
  ring

theorem part5 : Tendsto
      (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4 - 288 * h) / (h * Real.sqrt h))
      (𝓝[>] 0) (𝓝 (-768 * Real.sqrt 24)) := by
  let φ : ℝ → ℝ := fun u => -96 * k * (8 + 9 * k * u + 3 * k ^ 2 * u ^ 2) / (1 + k * u) ^ 3
  have hφ : ContinuousAt φ 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp
  have h0 : φ 0 = -768 * Real.sqrt 24 := by simp [φ, k]; ring
  have ht := comp_tendsto φ hφ
  rw [h0] at ht
  apply ht.congr'
  filter_upwards [eventually_pos] with h hh
  rw [F_eq h hh]
  have hu : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hhu : h = Real.sqrt h ^ 2 := (Real.sq_sqrt hh.le).symm
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hk2 := k_sq
  have hd : (1 + k * Real.sqrt h) ≠ 0 := by positivity
  simp only [φ]
  set u := Real.sqrt h
  rw [hhu]
  field_simp
  linear_combination (-12 * u ^ 2 - 4 * k * u ^ 3) * hk2


theorem F_lim : Tendsto (fun h : ℝ => freeEnergyDerivative (critical + h)) (𝓝[>] 0) (𝓝 (-4)) := by
  let φ : ℝ → ℝ := fun u => -4 * (1 + 3 * (k * u)) / (1 + k * u) ^ 3
  have hφ : ContinuousAt φ 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp
  have h0 : φ 0 = -4 := by simp [φ]
  have ht := comp_tendsto φ hφ
  rw [h0] at ht
  apply ht.congr'
  filter_upwards [eventually_pos] with h hh
  rw [F_eq h hh]

theorem part3 (c d : ℝ) (H : Tendsto
      (fun h : ℝ => (freeEnergyDerivative (critical + h) - c) / Real.sqrt h)
      (𝓝[>] 0) (𝓝 d)) : c = -4 ∧ d = 0 := by
  have h1 : Tendsto (fun h : ℝ => freeEnergyDerivative (critical + h) - c) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_sqrt_zero.mul H
    rw [zero_mul] at this
    apply this.congr'
    filter_upwards [eventually_pos] with h hh
    have hu : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
    field_simp
  have h2 := F_lim.sub_const c
  have hc : -4 - c = 0 := tendsto_nhds_unique h2 h1
  have hc' : c = -4 := by linarith
  refine ⟨hc', ?_⟩
  subst hc'
  have H' : Tendsto (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4) / Real.sqrt h)
      (𝓝[>] 0) (𝓝 d) := by
    simpa [sub_neg_eq_add] using H
  exact tendsto_nhds_unique H' part4

end OMA.X_arxiv_2409_07565

open OMA.X_arxiv_2409_07565 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_07565.main := by
  refine ⟨fun tr hc g A B => part1 tr hc g A B, fun g hg hg0 => part2 g hg hg0,
    fun c d H => part3 c d H, part4, part5⟩
