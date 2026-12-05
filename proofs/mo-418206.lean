import OMAStatements.S_mo_418206

/-!
# Disproof of OMA.S_mo_418206.main
-/

namespace OMA.Proof_mo_418206

open Filter
open scoped Topology

private abbrev l2Real : Type := lp (fun _ : ℕ => ℝ) 2

private noncomputable def e (n : ℕ) : l2Real :=
  lp.single (2 : ENNReal) n (1 : ℝ)

private lemma e_norm (n : ℕ) : ‖e n‖ = 1 := by
  simp [e, lp.norm_single]

private lemma e_inner (m n : ℕ) : inner ℝ (e m) (e n) = if m = n then 1 else 0 := by
  rw [lp.inner_eq_tsum]
  have he : ∀ k : ℕ, inner ℝ (e m k) (e n k) = if m = n ∧ k = m then 1 else 0 := by
    intro k
    simp only [e, lp.coeFn_single, Pi.single_apply]
    by_cases hkm : k = m <;> by_cases hkn : k = n <;> simp [hkm, hkn, eq_comm]
  simp_rw [he]
  by_cases hmn : m = n
  · subst hmn
    simp [tsum_ite_eq]
  · simp [hmn]

private lemma e_weak_null (φ : l2Real →L[ℝ] ℝ) :
    Tendsto (fun n => φ (e n)) atTop (𝓝 0) := by
  have hsum : ∀ F : Finset ℕ, ∑ n ∈ F, (φ (e n)) ^ 2 ≤ ‖φ‖ ^ 2 := by
    intro F
    let z : l2Real := ∑ n ∈ F, φ (e n) • e n
    have hz_norm_sq : ‖z‖ ^ 2 = ∑ n ∈ F, (φ (e n)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp [z]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        e_inner, mul_ite, mul_one, mul_zero]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp [hn, sq]
    have hφz : φ z = ∑ n ∈ F, (φ (e n)) ^ 2 := by
      simp [z, map_sum, map_smul, smul_eq_mul, sq]
    have hle : ∑ n ∈ F, (φ (e n)) ^ 2 ≤ ‖φ‖ * ‖z‖ := by
      rw [← hφz]
      exact (le_abs_self _).trans (φ.le_opNorm z)
    have hnn : 0 ≤ ∑ n ∈ F, (φ (e n)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [hz_norm_sq, norm_nonneg φ]
  have hs : Summable fun n => (φ (e n)) ^ 2 :=
    summable_of_sum_le (fun _ => sq_nonneg _) hsum
  have h0 : Tendsto (fun n => (φ (e n)) ^ 2) atTop (𝓝 0) := hs.tendsto_atTop_zero
  exact tendsto_zero_iff_norm_tendsto_zero.2 (by
    simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using h0.sqrt)

private lemma l2_netCondition {τ σ : ℝ} (hτ0 : 0 ≤ τ) (hσ0 : 0 ≤ 1 - σ)
    (hτ : 1 - τ ^ 2 ≤ (1 - σ) ^ 2) :
    OMA.S_mo_418206.NetCondition (Metric.closedBall (0 : l2Real) 1) τ σ := by
  intro I _ _ _ u x hu hweak hdist
  have htend : Tendsto (fun i => inner ℝ x (u i)) atTop (𝓝 (inner ℝ x x)) :=
    hweak (innerSL ℝ x)
  have hbound : ∀ i : I, τ ^ 2 ≤ 1 - 2 * inner ℝ x (u i) + ‖x‖ ^ 2 := by
    intro i
    have h1 : τ ^ 2 ≤ ‖u i - x‖ ^ 2 := by
      nlinarith [hdist i, hτ0, norm_nonneg (u i - x)]
    have h2 : ‖u i‖ ^ 2 ≤ 1 := by
      have hui : ‖u i‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu i
      nlinarith [norm_nonneg (u i)]
    have h3 : ‖u i - x‖ ^ 2 = ‖u i‖ ^ 2 - 2 * inner ℝ x (u i) + ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    linarith
  have hlim : Tendsto (fun i => 1 - 2 * inner ℝ x (u i) + ‖x‖ ^ 2) atTop
      (𝓝 (1 - 2 * inner ℝ x x + ‖x‖ ^ 2)) := by
    have hc1 : Tendsto (fun _ : I => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hc2 : Tendsto (fun i : I => 2 * inner ℝ x (u i)) atTop (𝓝 (2 * inner ℝ x x)) :=
      tendsto_const_nhds.mul htend
    have hc3 : Tendsto (fun _ : I => ‖x‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := tendsto_const_nhds
    exact (hc1.sub hc2).add hc3
  have hle : τ ^ 2 ≤ 1 - 2 * inner ℝ x x + ‖x‖ ^ 2 :=
    ge_of_tendsto hlim (Eventually.of_forall hbound)
  rw [real_inner_self_eq_norm_sq] at hle
  have hxsq : ‖x‖ ^ 2 ≤ (1 - σ) ^ 2 := by linarith
  have hdiff : (1 - σ - ‖x‖) * (1 - σ + ‖x‖) ≥ 0 := by linarith
  nlinarith [norm_nonneg x]

lemma main_disproof : ¬ (type_of% @OMA.S_mo_418206.main) := by
  rintro ⟨b, a, hb_pos, hb_lt, ha_gt, hmain⟩
  let σ : ℝ := (1 + 1 / a) / 2
  have ha_pos : 0 < a := by linarith
  have hσ_pos : 0 < σ := by positivity
  have hσ_lt : σ < 1 := by
    have h1a : 1 / a < 1 := (div_lt_one ha_pos).2 ha_gt
    dsimp [σ]
    linarith
  have haσ_gt : 1 < a * σ := by
    dsimp [σ]
    have : a * ((1 + 1 / a) / 2) = (a + 1) / 2 := by
      field_simp [ha_pos.ne']
    linarith
  let s : ℝ := (1 - σ) ^ 2 / 2
  have hs_pos : 0 < s := by positivity
  have hs_lt : s < 1 / 2 := by
    have h1σ : 1 - σ < 1 := by linarith
    have hsq : (1 - σ) ^ 2 < 1 := by nlinarith
    dsimp [s]
    linarith
  let τ : ℝ := 1 - s
  have hτ_pos : 0 < τ := by dsimp [τ]; linarith
  have hτ_lt : τ < 1 := by dsimp [τ]; linarith
  have hτ_sq : 1 - τ ^ 2 ≤ (1 - σ) ^ 2 := by
    have hs2 : 1 - τ ^ 2 = 2 * s - s ^ 2 := by dsimp [τ]; ring
    have h2s : 2 * s = (1 - σ) ^ 2 := by dsimp [s]; ring
    nlinarith [sq_nonneg s]
  have hnet_true : OMA.S_mo_418206.NetCondition (Metric.closedBall (0 : l2Real) 1) τ σ :=
    l2_netCondition hτ_pos.le (by linarith) hτ_sq
  have hK_conv : closure (convexHull ℝ (Metric.closedBall (0 : l2Real) 1)) =
      Metric.closedBall (0 : l2Real) 1 := by
    rw [(convex_closedBall (0 : l2Real) 1).convexHull_eq, Metric.isClosed_closedBall.closure_eq]
  have hnet_K : OMA.S_mo_418206.NetCondition (Metric.closedBall (0 : l2Real) 1) (b * τ) (a * σ) :=
    (hmain l2Real (Metric.closedBall 0 1) Set.Subset.rfl hK_conv τ σ hτ_pos hτ_lt hσ_pos hσ_lt).1
      hnet_true
  have h0_le : ‖(0 : l2Real)‖ ≤ 1 - a * σ := by
    refine hnet_K ℕ e 0 ?_ (fun φ => by simpa using e_weak_null φ) ?_
    · intro n
      simp [Metric.mem_closedBall, dist_zero_right, e_norm]
    · intro n
      have hbt : b * τ ≤ 1 := by nlinarith
      simpa [e_norm] using hbt
  simp at h0_le
  linarith

end OMA.Proof_mo_418206

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418206.main) :=
  OMA.Proof_mo_418206.main_disproof
