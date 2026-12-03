import OMAReductions.R_erdos_371_R3
import Mathlib

-- READY step erdos-371.R3.H1 | PR 116750 | by LB1 (claude-code, claude-opus-5-5)


open Filter Topology Real Asymptotics

namespace LB1b7ns

theorem id_div_log_atTop : Tendsto (fun y : ℝ => y / Real.log y) atTop atTop := by
  have h0 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h0, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with y hy
    exact div_pos (Real.log_pos hy) (by linarith)
  have h2 := h1.inv_tendsto_nhdsGT_zero
  refine h2.congr ?_
  intro y
  simp

end LB1b7ns

theorem LB1half (cnt : ℕ → ℕ) :
    (∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ((k : ℤ) + 1) * |2 * ((cnt N : ℕ) : ℤ) - 1 * N| < 2 * N) →
      Filter.Tendsto (fun N : ℕ => ((cnt N : ℕ) : ℝ) / N) Filter.atTop (nhds (1 / 2)) := by
  intro H
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := H ⌈1 / ε⌉₊
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN0 : N ≥ N₀ := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have h := hN₀ N hN0
  have h'' := (Int.cast_lt (R := ℝ)).mpr h
  have h' : (((⌈1 / ε⌉₊ : ℕ) : ℝ) + 1) * |2 * ((cnt N : ℕ) : ℝ) - N| < 2 * N := by
    push_cast at h''
    simp only [one_mul] at h''
    linarith
  have hk : 1 < (((⌈1 / ε⌉₊ : ℕ) : ℝ) + 1) * ε := by
    have := Nat.le_ceil (1 / ε)
    rw [div_le_iff₀ hε] at this
    nlinarith
  set a := |2 * ((cnt N : ℕ) : ℝ) - N| with ha_def
  have ha : 0 ≤ a := abs_nonneg _
  have key : a < ε * (2 * N) := by
    nlinarith [mul_le_mul_of_nonneg_left hk.le ha, mul_lt_mul_of_pos_left h' hε]
  rw [Real.dist_eq]
  have e : ((cnt N : ℕ) : ℝ) / N - 1 / 2 = (2 * ((cnt N : ℕ) : ℝ) - N) / (2 * N) := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * N), div_lt_iff₀ (by positivity)]
  exact key

theorem LB1e359 (Good : (ℕ → ℕ) → Prop) :
    (∀ A : ℕ → ℕ, Good A → (fun k ↦ (A k : ℝ)) ~[Filter.atTop]
        (fun k ↦ k * (k : ℝ).log / (k : ℝ).log.log)) →
      ∀ A : ℕ → ℕ, Good A → Filter.atTop.Tendsto (fun k ↦ (A k : ℝ) / k) Filter.atTop := by
  intro H A hA
  have h1 := H A hA
  have h2 : (fun k : ℕ ↦ (A k : ℝ) / k) ~[atTop]
      (fun k : ℕ ↦ (k * (k : ℝ).log / (k : ℝ).log.log) / k) :=
    h1.div (Asymptotics.IsEquivalent.refl)
  rw [h2.tendsto_atTop_iff]
  have h3 : Tendsto (fun k : ℕ ↦ (k : ℝ).log / (k : ℝ).log.log) atTop atTop :=
    LB1b7ns.id_div_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  field_simp


theorem OMA.solution : OMA.R_erdos_371_R3.H1 := fun h => LB1half (fun N => ((Finset.Icc 1 N).filter (fun n => OMA.S_erdos_371.largestPrimeFactor n < OMA.S_erdos_371.largestPrimeFactor (n + 1))).card) h
